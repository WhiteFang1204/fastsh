use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

use deno_task_shell::{ExecuteResult, ShellCommand, ShellCommandContext, ShellPipeReader, ShellPipeWriter};
use futures::future::LocalBoxFuture;
use futures::FutureExt;
use grep_matcher::Matcher;
use grep_regex::RegexMatcherBuilder;
use serde::de::{self, MapAccess, SeqAccess, Visitor};
use serde::ser::{SerializeMap, SerializeSeq};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::Number;

use crate::args::{FlagSpec, ParseOptions, ParsedValue, PosixArgParser};
use crate::shell::search::{WalkConfig, WorkspaceWalk};
use crate::shell::{arg_strings, canonicalize_clean, format_path_display, ExecCtx, PathAccess};
use crate::workspace_cache;

const MAX_JQ_DEPTH: usize = 64;
const MAX_JQ_REGEX_CACHE: usize = 64;
const MAX_OUTLINE_FILE_BYTES: u64 = 2 * 1024 * 1024;

// ============================================================================
// Insertion-ordered JSON value for `jq` (zero extra crates, O(1) on large maps)
// ============================================================================

const JQ_MAP_INDEX_THRESHOLD: usize = 16;

#[derive(Clone, Debug, Default)]
struct JqMap {
    entries: Vec<(String, Value)>,
    // Boxed so small (<16-key) objects stay 32B instead of 72B on the heap.
    #[allow(clippy::box_collection)]
    index: Option<Box<HashMap<String, usize>>>,
}

impl JqMap {
    fn new() -> Self {
        Self::default()
    }

    fn ensure_index(&mut self) {
        if self.index.is_none() && self.entries.len() >= JQ_MAP_INDEX_THRESHOLD {
            let mut idx = HashMap::with_capacity(self.entries.len() * 2);
            for (i, (k, _)) in self.entries.iter().enumerate() {
                idx.insert(k.clone(), i);
            }
            self.index = Some(Box::new(idx));
        }
    }

    fn insert(&mut self, key: String, val: Value) {
        if let Some(ref mut idx) = self.index {
            if let Some(&pos) = idx.get(&key) {
                self.entries[pos].1 = val;
                return;
            }
            let pos = self.entries.len();
            idx.insert(key.clone(), pos);
            self.entries.push((key, val));
            return;
        }
        if let Some((_, existing)) = self.entries.iter_mut().find(|(k, _)| k == &key) {
            *existing = val;
            return;
        }
        self.entries.push((key, val));
        self.ensure_index();
    }

    fn get(&self, key: &str) -> Option<&Value> {
        if let Some(ref idx) = self.index {
            return idx.get(key).map(|&pos| &self.entries[pos].1);
        }
        self.entries
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn keys(&self) -> impl Iterator<Item = &String> {
        self.entries.iter().map(|(k, _)| k)
    }

    fn values(&self) -> impl Iterator<Item = &Value> {
        self.entries.iter().map(|(_, v)| v)
    }

    fn iter(&self) -> std::slice::Iter<'_, (String, Value)> {
        self.entries.iter()
    }

    fn sort_keys_recursive(&mut self) {
        self.entries.sort_by(|a, b| a.0.cmp(&b.0));
        for (_, v) in &mut self.entries {
            v.sort_keys_recursive();
        }
        if let Some(ref mut idx) = self.index {
            idx.clear();
            for (i, (k, _)) in self.entries.iter().enumerate() {
                idx.insert(k.clone(), i);
            }
        }
    }
}

impl<'a> IntoIterator for &'a JqMap {
    type Item = &'a (String, Value);
    type IntoIter = std::slice::Iter<'a, (String, Value)>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter()
    }
}

#[derive(Clone, Debug)]
enum Value {
    Null,
    Bool(bool),
    Number(Number),
    String(String),
    Array(Vec<Value>),
    Object(Box<JqMap>),
}

impl Value {
    fn is_null(&self) -> bool {
        matches!(self, Self::Null)
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    #[cfg(test)]
    fn as_f64(&self) -> Option<f64> {
        match self {
            Self::Number(n) => n.as_f64(),
            _ => None,
        }
    }

    fn sort_keys_recursive(&mut self) {
        match self {
            Self::Array(arr) => {
                for v in arr {
                    v.sort_keys_recursive();
                }
            }
            Self::Object(map) => map.sort_keys_recursive(),
            _ => {}
        }
    }
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        jq_eq(self, other)
    }
}

impl Serialize for Value {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Null => serializer.serialize_unit(),
            Self::Bool(b) => serializer.serialize_bool(*b),
            Self::Number(n) => n.serialize(serializer),
            Self::String(s) => serializer.serialize_str(s),
            Self::Array(arr) => {
                let mut seq = serializer.serialize_seq(Some(arr.len()))?;
                for elem in arr {
                    seq.serialize_element(elem)?;
                }
                seq.end()
            }
            Self::Object(map) => {
                let mut m = serializer.serialize_map(Some(map.len()))?;
                for (k, v) in map.iter() {
                    m.serialize_entry(k, v)?;
                }
                m.end()
            }
        }
    }
}

impl<'de> Deserialize<'de> for Value {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct JqVisitor;

        impl<'de> Visitor<'de> for JqVisitor {
            type Value = Value;

            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("any valid JSON value")
            }

            fn visit_bool<E>(self, v: bool) -> Result<Value, E> {
                Ok(Value::Bool(v))
            }

            fn visit_i64<E>(self, v: i64) -> Result<Value, E> {
                Ok(Value::Number(Number::from(v)))
            }

            fn visit_u64<E>(self, v: u64) -> Result<Value, E> {
                Ok(Value::Number(Number::from(v)))
            }

            fn visit_f64<E: de::Error>(self, v: f64) -> Result<Value, E> {
                Ok(Number::from_f64(v).map(Value::Number).unwrap_or(Value::Null))
            }

            fn visit_str<E: de::Error>(self, v: &str) -> Result<Value, E> {
                Ok(Value::String(v.to_owned()))
            }

            fn visit_string<E>(self, v: String) -> Result<Value, E> {
                Ok(Value::String(v))
            }

            fn visit_none<E>(self) -> Result<Value, E> {
                Ok(Value::Null)
            }

            fn visit_unit<E>(self) -> Result<Value, E> {
                Ok(Value::Null)
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
                let mut vec = Vec::with_capacity(seq.size_hint().unwrap_or(0));
                while let Some(elem) = seq.next_element()? {
                    vec.push(elem);
                }
                Ok(Value::Array(vec))
            }

            fn visit_map<A: MapAccess<'de>>(self, mut access: A) -> Result<Value, A::Error> {
                let mut map = JqMap::new();
                while let Some((k, v)) = access.next_entry::<String, Value>()? {
                    map.insert(k, v);
                }
                Ok(Value::Object(Box::new(map)))
            }
        }

        deserializer.deserialize_any(JqVisitor)
    }
}

#[cfg(test)]
impl From<serde_json::Value> for Value {
    fn from(v: serde_json::Value) -> Self {
        match v {
            serde_json::Value::Null => Self::Null,
            serde_json::Value::Bool(b) => Self::Bool(b),
            serde_json::Value::Number(n) => Self::Number(n),
            serde_json::Value::String(s) => Self::String(s),
            serde_json::Value::Array(a) => Self::Array(a.into_iter().map(Self::from).collect()),
            serde_json::Value::Object(m) => {
                let mut out = JqMap::new();
                for (k, val) in m {
                    out.insert(k, Self::from(val));
                }
                Self::Object(Box::new(out))
            }
        }
    }
}

#[cfg(test)]
impl PartialEq<serde_json::Value> for Value {
    fn eq(&self, other: &serde_json::Value) -> bool {
        let converted = Value::from(other.clone());
        jq_eq(self, &converted)
    }
}

thread_local! {
    static JQ_REGEX_CACHE: RefCell<HashMap<String, Option<grep_regex::RegexMatcher>>> =
        RefCell::new(HashMap::new());
}

fn jq_regex_test(pattern: &str, haystack: &str) -> bool {
    JQ_REGEX_CACHE.with(|cell| {
        let mut cache = cell.borrow_mut();
        if !cache.contains_key(pattern) {
            if cache.len() >= MAX_JQ_REGEX_CACHE {
                cache.clear();
            }
            let compiled = RegexMatcherBuilder::new().build(pattern).ok();
            cache.insert(pattern.to_string(), compiled);
        }
        cache
            .get(pattern)
            .and_then(|opt| opt.as_ref())
            .and_then(|rm| rm.is_match(haystack.as_bytes()).ok())
            .unwrap_or(false)
    })
}

// ============================================================================
// Built-in: `jq` (pure Rust on serde_json)
// ============================================================================

pub struct JqCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for JqCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_jq_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(crate) const JQ_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("raw_output", Some('r'), Some("raw-output")),
    FlagSpec::flag("raw_input", Some('R'), Some("raw-input")),
    FlagSpec::flag("compact_output", Some('c'), Some("compact-output")),
    FlagSpec::flag("null_input", Some('n'), Some("null-input")),
    FlagSpec::flag("slurp", Some('s'), Some("slurp")),
    FlagSpec::flag("exit_status", Some('e'), Some("exit-status")),
    FlagSpec::flag("monochrome", Some('M'), Some("monochrome-output")),
    FlagSpec::flag("sort_keys", Some('S'), Some("sort-keys")),
    FlagSpec::pair("arg", None, Some("arg")),
    FlagSpec::pair("argjson", None, Some("argjson")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

fn is_valid_jq_var_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    !bytes.is_empty()
        && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes[1..]
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

/// Pre-execution probe for the safe external fallback: a filter that uses jq features
/// outside the built-in subset (`. as $x`, `reduce`, `def`, `@csv`, `$ENV`, `|=`, ...)
/// is handed to a real `jq` on `PATH` instead of failing. Runs before any input is
/// read, so piped stdin stays unconsumed. Only [`JqParseError::Unsupported`] qualifies:
/// syntax typos and depth-limit rejections stay fail-closed built-in errors (exit 3).
pub(crate) fn jq_unsupported_filter_reason(args: &[String]) -> Option<String> {
    let parsed = PosixArgParser::parse("jq", JQ_SPECS, args, ParseOptions::default()).ok()?;
    if parsed.has("help") {
        return None;
    }
    let mut vars: HashMap<String, Value> = HashMap::new();
    vars.insert("ARGS".to_string(), Value::Null);
    for (_, val) in parsed.occurrences() {
        if let ParsedValue::Pair(name, _) = val {
            if is_valid_jq_var_name(name) {
                vars.entry(name.clone()).or_insert(Value::Null);
            }
        }
    }
    let filter = parsed.positionals().first().map_or(".", String::as_str);
    let err = match parse_jq_expr(filter) {
        Ok(ast) => validate_jq_vars(&ast, &vars).err()?,
        Err(e) => e,
    };
    match err.kind() {
        JqParseErrorKind::Unsupported(what) => Some(format!("unsupported jq filter ({what})")),
        JqParseErrorKind::Syntax(_) => None,
    }
}

pub(crate) fn run_jq_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("jq", JQ_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 2;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "jq",
            "[OPTIONS] [FILTER] [FILE...]",
            "Filter and transform JSON inputs.",
            JQ_SPECS,
        );
        let _ = stdout.write_all(usage.as_bytes());
        return 0;
    }
    let raw_out = parsed.has("raw_output");
    let raw_input = parsed.has("raw_input");
    let compact = parsed.has("compact_output");
    let null_input = parsed.has("null_input");
    let slurp = parsed.has("slurp");
    let exit_status = parsed.has("exit_status");
    let sort_keys = parsed.has("sort_keys");
    let _monochrome = parsed.has("monochrome");

    // jq 1.7 semantics: the first binding of a name wins (later duplicates are still
    // JSON-validated but ignored); names that are not valid identifiers are only
    // reachable via `$ARGS.named[...]`; `$ARGS` itself is always the built-in object.
    let mut vars: HashMap<String, Value> = HashMap::new();
    let mut named = JqMap::new();
    for (id, val) in parsed.occurrences() {
        let (name, v) = match (id, val) {
            ("arg", ParsedValue::Pair(name, raw)) => (name, Value::String(raw.clone())),
            ("argjson", ParsedValue::Pair(name, raw)) => match serde_json::from_str::<Value>(raw) {
                Ok(v) => (name, v),
                Err(e) => {
                    let _ = stderr.write_line(&format!(
                        "jq: invalid JSON text passed to --argjson for '{name}': {e}"
                    ));
                    return 2;
                }
            },
            _ => continue,
        };
        if named.get(name).is_some() {
            continue;
        }
        if is_valid_jq_var_name(name) && name != "ARGS" {
            vars.insert(name.clone(), v.clone());
        }
        named.insert(name.clone(), v);
    }
    let mut args_obj = JqMap::new();
    args_obj.insert("positional".to_string(), Value::Array(Vec::new()));
    args_obj.insert("named".to_string(), Value::Object(Box::new(named)));
    vars.insert("ARGS".to_string(), Value::Object(Box::new(args_obj)));

    let pos = parsed.into_positionals();
    let expr_str = pos.first().cloned().unwrap_or_else(|| ".".to_string());
    let files = if pos.len() > 1 { pos[1..].to_vec() } else { Vec::new() };
    // Both error kinds exit 3; `Unsupported` renders with the
    // `jq: unsupported in built-in jq:` prefix the post-run host-`jq` fallback keys on.
    let ast = match parse_jq_expr(&expr_str) {
        Ok(a) => a,
        Err(e) => {
            let _ = stderr.write_line(&e.to_string());
            return 3;
        }
    };
    if let Err(e) = validate_jq_vars(&ast, &vars) {
        let _ = stderr.write_line(&e.to_string());
        return 3;
    }

    let roots = if null_input {
        vec![Value::Null]
    } else {
        let targets = if files.is_empty() {
            vec!["-".to_string()]
        } else {
            files
        };

        let mut inputs: Vec<Value> = Vec::new();
        let mut raw_slurp_buf = String::new();
        for t in targets {
            if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                return 124;
            }
            let raw_bytes = if t == "-" {
                let mut b = Vec::new();
                if let Err(e) = stdin.clone().pipe_to(&mut b) {
                    let _ = stderr.write_line(&format!("jq: {e}"));
                    return 2;
                }
                b
            } else if crate::shell::fence::is_null_device(&t) {
                // `/dev/null` / `NUL`: an empty input file, never a path lookup.
                Vec::new()
            } else {
                let full = match ctx.resolve_path(cwd, &t, PathAccess::Read) {
                    Ok(p) => p,
                    Err(msg) => {
                        let _ = stderr.write_line(&msg);
                        return 1;
                    }
                };
                match workspace_cache::global().read_file_verified(&full) {
                    Ok(b) => (*b).clone(),
                    Err(e) => {
                        let _ = stderr.write_line(&format!("jq: {t}: {e}"));
                        return 2;
                    }
                }
            };
            let decoded =
                crate::encoding::decode_vec_smart(raw_bytes, ctx.fallback_preference(), true);
            ctx.record_lossy_replacements(decoded.invalid_sequences);
            let raw_text = decoded.text;
            let text = raw_text.strip_prefix('\u{feff}').unwrap_or(&raw_text);
            if raw_input {
                if slurp {
                    raw_slurp_buf.push_str(text);
                } else {
                    for line in text.lines() {
                        inputs.push(Value::String(line.trim_end_matches('\r').to_string()));
                    }
                }
            } else {
                let de = serde_json::Deserializer::from_str(text).into_iter::<Value>();
                for item in de {
                    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                        return 124;
                    }
                    match item {
                        Ok(v) => inputs.push(v),
                        Err(e) => {
                            let _ = stderr.write_line(&format!("jq: JSON parse error: {e}"));
                            return 4;
                        }
                    }
                }
            }
        }

        if raw_input && slurp {
            vec![Value::String(raw_slurp_buf)]
        } else if slurp {
            vec![Value::Array(inputs)]
        } else {
            inputs
        }
    };
    let mut results = Vec::new();
    for root in roots {
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return 124;
        }
        match eval_jq_with_vars(&ast, &root, &vars, &ctx.stats.abort_flag) {
            Ok(mut vals) => results.append(&mut vals),
            Err(e) => {
                if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                    return 124;
                }
                let _ = stderr.write_line(&e);
                return 5;
            }
        }
    }

    let mut out = String::new();
    let mut last_truthy = false;
    for v in &mut results {
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return 124;
        }
        if sort_keys {
            v.sort_keys_recursive();
        }
        last_truthy = !matches!(v, Value::Null | Value::Bool(false));
        if raw_out {
            if let Value::String(s) = v {
                out.push_str(s);
                out.push('\n');
                continue;
            }
        }
        let s = if compact {
            serde_json::to_string(&*v).unwrap_or_default()
        } else {
            serde_json::to_string_pretty(&*v).unwrap_or_default()
        };
        out.push_str(&s);
        out.push('\n');
    }
    if !out.is_empty() {
        let _ = stdout.write_all(out.as_bytes());
    }
    if exit_status && (!last_truthy || results.is_empty()) {
        1
    } else {
        0
    }
}

#[derive(Clone, Debug)]
enum JqExpr {
    Identity,
    Empty,
    Literal(Value),
    Var(String),
    Pipe(Box<JqExpr>, Box<JqExpr>),
    Comma(Box<JqExpr>, Box<JqExpr>),
    Field(String, bool),
    Index(Box<JqExpr>, bool),
    /// `target[key]` or `target."k_\(.id)"`: evaluates both `target` and `key` against the same input.
    Lookup(Box<(JqExpr, JqExpr)>, bool),
    Slice(Option<Box<JqExpr>>, Option<Box<JqExpr>>, bool),
    Iter(bool),
    Builtin(String, Option<Box<JqExpr>>),
    BinOp(String, Box<JqExpr>, Box<JqExpr>),
    Neg(Box<JqExpr>),
    ArrayCtor(Option<Box<JqExpr>>),
    ObjCtor(Vec<(JqKey, JqExpr)>),
    IfElse(Box<JqExpr>, Box<JqExpr>, Box<JqExpr>),
    /// `"text \(expr) text"`: string interpolation (each `Expr` part renders like `tostring`).
    StrInterp(Box<[JqStrPart]>),
}

#[derive(Clone, Debug)]
enum JqStrPart {
    Lit(String),
    Expr(Box<JqExpr>),
}

#[derive(Clone, Debug)]
enum JqKey {
    Static(String),
    Dynamic(Box<JqExpr>),
}

impl Drop for JqExpr {
    fn drop(&mut self) {
        fn drain_children(node: &mut JqExpr, stack: &mut Vec<JqExpr>) {
            match node {
                JqExpr::Identity
                | JqExpr::Empty
                | JqExpr::Literal(_)
                | JqExpr::Var(_)
                | JqExpr::Field(_, _)
                | JqExpr::Iter(_) => {}
                JqExpr::Pipe(a, b) | JqExpr::Comma(a, b) | JqExpr::BinOp(_, a, b) => {
                    stack.push(std::mem::replace(a.as_mut(), JqExpr::Empty));
                    stack.push(std::mem::replace(b.as_mut(), JqExpr::Empty));
                }
                JqExpr::Index(a, _) | JqExpr::Neg(a) => {
                    stack.push(std::mem::replace(a.as_mut(), JqExpr::Empty));
                }
                JqExpr::Lookup(pair, _) => {
                    stack.push(std::mem::replace(&mut pair.0, JqExpr::Empty));
                    stack.push(std::mem::replace(&mut pair.1, JqExpr::Empty));
                }
                JqExpr::Slice(a, b, _) => {
                    if let Some(x) = a {
                        stack.push(std::mem::replace(x.as_mut(), JqExpr::Empty));
                    }
                    if let Some(x) = b {
                        stack.push(std::mem::replace(x.as_mut(), JqExpr::Empty));
                    }
                }
                JqExpr::Builtin(_, opt) | JqExpr::ArrayCtor(opt) => {
                    if let Some(x) = opt {
                        stack.push(std::mem::replace(x.as_mut(), JqExpr::Empty));
                    }
                }
                JqExpr::ObjCtor(entries) => {
                    for (k, v) in std::mem::take(entries) {
                        if let JqKey::Dynamic(ke) = k {
                            stack.push(*ke);
                        }
                        stack.push(v);
                    }
                }
                JqExpr::IfElse(c, t, e) => {
                    stack.push(std::mem::replace(c.as_mut(), JqExpr::Empty));
                    stack.push(std::mem::replace(t.as_mut(), JqExpr::Empty));
                    stack.push(std::mem::replace(e.as_mut(), JqExpr::Empty));
                }
                JqExpr::StrInterp(parts) => {
                    for p in std::mem::take(parts).into_vec() {
                        if let JqStrPart::Expr(e) = p {
                            stack.push(*e);
                        }
                    }
                }
            }
        }
        let mut stack = Vec::new();
        drain_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_children(&mut node, &mut stack);
        }
    }
}

/// Why a jq filter failed to compile. Boxed to 8 bytes so deep recursive
/// `Result<(JqExpr, usize), JqParseError>` debug stack frames fit inside tight
/// 512 KiB / Windows ARM64 stacks.
#[derive(Clone, Debug, PartialEq)]
enum JqParseErrorKind {
    Syntax(String),
    Unsupported(&'static str),
}

#[derive(Clone, Debug, PartialEq)]
struct JqParseError(Box<JqParseErrorKind>);

impl JqParseError {
    #[allow(non_snake_case)]
    fn Unsupported(what: &'static str) -> Self {
        Self(Box::new(JqParseErrorKind::Unsupported(what)))
    }

    fn kind(&self) -> &JqParseErrorKind {
        &self.0
    }
}

impl From<String> for JqParseError {
    fn from(msg: String) -> Self {
        Self(Box::new(JqParseErrorKind::Syntax(msg)))
    }
}

impl From<&str> for JqParseError {
    fn from(msg: &str) -> Self {
        Self(Box::new(JqParseErrorKind::Syntax(msg.to_string())))
    }
}

impl std::fmt::Display for JqParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.kind() {
            JqParseErrorKind::Syntax(msg) => f.write_str(msg),
            JqParseErrorKind::Unsupported(what) => {
                write!(f, "jq: unsupported in built-in jq: {what}")
            }
        }
    }
}

const JQ_UNSUPPORTED_UPDATE: &str = "assignment/update operators (=, |=, +=, -=, *=, /=, %=, //=)";
const JQ_UNSUPPORTED_FUNCTION: &str = "a function outside the built-in jq subset";

#[derive(Clone, Debug, PartialEq)]
enum JqStrPartRaw {
    Lit(String),
    Expr(String),
}

#[derive(Clone, Debug, PartialEq)]
enum JqTokKind {
    Dot,
    Ident(String),
    Var(String),
    Int(i64),
    UInt(u64),
    Float(f64),
    Str(String),
    StrInterp(Box<[JqStrPartRaw]>),
    Pipe,
    Comma,
    Colon,
    Question,
    LParen,
    RParen,
    LBrack,
    RBrack,
    LBrace,
    RBrace,
    Eq,
    Ne,
    Le,
    Ge,
    Lt,
    Gt,
    Plus,
    Minus,
    Star,
    Slash,
    Alt,
    Percent,
}

#[derive(Clone, Debug)]
struct JqTok {
    kind: JqTokKind,
    ws_before: bool,
}

fn decode_jq_str_chunk(chunk: &str) -> Result<String, String> {
    serde_json::from_str::<String>(&format!("\"{chunk}\""))
        .map_err(|e| format!("jq: invalid string literal: {e}"))
}

/// Scans a `\(...)` interpolation body starting just after `\(`; returns its raw source
/// and the index just past the matching `)`. Nested strings (which may hold parens or
/// further interpolations) and `#` comments are skipped; nesting is depth-bounded.
fn scan_jq_interp_expr(src: &str, start: usize, depth: usize) -> Result<(String, usize), String> {
    if depth > MAX_JQ_DEPTH {
        return Err("jq: filter nesting exceeds maximum depth".into());
    }
    let bytes = src.as_bytes();
    let mut paren_depth = 1usize;
    let mut i = start;
    while i < bytes.len() {
        match bytes[i] {
            b'#' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'"' => {
                let (_, next) = scan_jq_string_literal(src, i, depth + 1)?;
                i = next;
            }
            b'(' => {
                paren_depth += 1;
                i += 1;
            }
            b')' => {
                paren_depth -= 1;
                i += 1;
                if paren_depth == 0 {
                    return Ok((src[start..i - 1].to_string(), i));
                }
            }
            _ => i += 1,
        }
    }
    Err("jq: unterminated string interpolation".into())
}

/// Scans a jq string starting at `src[start] == '"'`; returns its token (plain `Str`
/// when no unescaped `\(` appears) and the index just past the closing quote.
fn scan_jq_string_literal(src: &str, start: usize, depth: usize) -> Result<(JqTokKind, usize), String> {
    if depth > MAX_JQ_DEPTH {
        return Err("jq: filter nesting exceeds maximum depth".into());
    }
    let bytes = src.as_bytes();
    let mut parts: Vec<JqStrPartRaw> = Vec::new();
    let mut chunk_start = start + 1;
    let mut has_interp = false;
    let mut i = start + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                if has_interp {
                    if chunk_start < i {
                        parts.push(JqStrPartRaw::Lit(decode_jq_str_chunk(&src[chunk_start..i])?));
                    }
                    return Ok((JqTokKind::StrInterp(parts.into_boxed_slice()), i + 1));
                }
                let s = serde_json::from_str::<String>(&src[start..=i])
                    .map_err(|e| format!("jq: invalid string literal: {e}"))?;
                return Ok((JqTokKind::Str(s), i + 1));
            }
            b'\\' if bytes.get(i + 1) == Some(&b'(') => {
                if chunk_start < i {
                    parts.push(JqStrPartRaw::Lit(decode_jq_str_chunk(&src[chunk_start..i])?));
                }
                has_interp = true;
                let (raw, next) = scan_jq_interp_expr(src, i + 2, depth)?;
                parts.push(JqStrPartRaw::Expr(raw));
                i = next;
                chunk_start = i;
            }
            b'\\' => i += 2,
            _ => i += 1,
        }
    }
    Err("jq: unterminated string literal".into())
}

fn tokenize_jq(src: &str) -> Result<Vec<JqTok>, JqParseError> {
    let mut toks = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut ws_before = true;

    while i < bytes.len() {
        let ch = src[i..].chars().next().unwrap();
        if ch.is_whitespace() {
            ws_before = true;
            i += ch.len_utf8();
            continue;
        }
        if ch == '#' {
            ws_before = true;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        let cur_ws = ws_before;
        ws_before = false;

        if ch == '"' {
            let (kind, next) = scan_jq_string_literal(src, i, 0)?;
            toks.push(JqTok {
                kind,
                ws_before: cur_ws,
            });
            i = next;
            continue;
        }

        if ch.is_ascii_digit() || (ch == '.' && bytes.get(i + 1).is_some_and(|b| b.is_ascii_digit())) {
            let start = i;
            let mut is_float = false;
            if ch == '.' {
                is_float = true;
                i += 1;
            }
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b'.' && bytes.get(i + 1).is_some_and(|b| b.is_ascii_digit()) {
                is_float = true;
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            if i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
                is_float = true;
                i += 1;
                if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
                    i += 1;
                }
                if i >= bytes.len() || !bytes[i].is_ascii_digit() {
                    return Err(format!("jq: invalid number literal '{}'", &src[start..i]).into());
                }
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            let num_str = &src[start..i];
            let kind = if is_float {
                let f = num_str
                    .parse::<f64>()
                    .map_err(|_| format!("jq: invalid number '{num_str}'"))?;
                if !f.is_finite() {
                    return Err(format!("jq: non-finite number '{num_str}'").into());
                }
                JqTokKind::Float(f)
            } else if let Ok(v) = num_str.parse::<i64>() {
                JqTokKind::Int(v)
            } else if let Ok(v) = num_str.parse::<u64>() {
                JqTokKind::UInt(v)
            } else {
                let f = num_str
                    .parse::<f64>()
                    .map_err(|_| format!("jq: invalid number '{num_str}'"))?;
                if !f.is_finite() {
                    return Err(format!("jq: non-finite number '{num_str}'").into());
                }
                JqTokKind::Float(f)
            };
            toks.push(JqTok {
                kind,
                ws_before: cur_ws,
            });
            continue;
        }

        if ch == '$' {
            i += 1;
            let start = i;
            if i < bytes.len() && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                toks.push(JqTok {
                    kind: JqTokKind::Var(src[start..i].to_string()),
                    ws_before: cur_ws,
                });
                continue;
            }
            return Err("jq: expected variable name after '$'".into());
        }

        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            toks.push(JqTok {
                kind: JqTokKind::Ident(src[start..i].to_string()),
                ws_before: cur_ws,
            });
            continue;
        }

        // Real jq syntax outside the built-in subset is `Unsupported` (host-`jq`
        // fallback eligible), never a syntax error.
        let two = src.get(i..i + 2).unwrap_or("");
        if src[i..].starts_with("//=") || matches!(two, "|=" | "+=" | "-=" | "*=" | "/=" | "%=") {
            return Err(JqParseError::Unsupported(JQ_UNSUPPORTED_UPDATE));
        }
        match ch {
            '=' if two != "==" => return Err(JqParseError::Unsupported(JQ_UNSUPPORTED_UPDATE)),
            '.' if two == ".." => {
                return Err(JqParseError::Unsupported("recursive descent `..`"));
            }
            ';' => {
                return Err(JqParseError::Unsupported("multi-argument functions (`;`)"));
            }
            '@' => {
                return Err(JqParseError::Unsupported(
                    "`@format` strings (@csv, @tsv, @json, @base64, @uri, @html, @sh, ...)",
                ));
            }
            _ => {}
        }
        let kind = match two {
            "//" => {
                i += 2;
                JqTokKind::Alt
            }
            "==" => {
                i += 2;
                JqTokKind::Eq
            }
            "!=" => {
                i += 2;
                JqTokKind::Ne
            }
            "<=" => {
                i += 2;
                JqTokKind::Le
            }
            ">=" => {
                i += 2;
                JqTokKind::Ge
            }
            _ => {
                i += ch.len_utf8();
                match ch {
                    '.' => JqTokKind::Dot,
                    '|' => JqTokKind::Pipe,
                    ',' => JqTokKind::Comma,
                    ':' => JqTokKind::Colon,
                    '?' => JqTokKind::Question,
                    '(' => JqTokKind::LParen,
                    ')' => JqTokKind::RParen,
                    '[' => JqTokKind::LBrack,
                    ']' => JqTokKind::RBrack,
                    '{' => JqTokKind::LBrace,
                    '}' => JqTokKind::RBrace,
                    '<' => JqTokKind::Lt,
                    '>' => JqTokKind::Gt,
                    '+' => JqTokKind::Plus,
                    '-' => JqTokKind::Minus,
                    '*' => JqTokKind::Star,
                    '/' => JqTokKind::Slash,
                    '%' => JqTokKind::Percent,
                    other => return Err(format!("jq: unexpected character '{other}'").into()),
                }
            }
        };
        toks.push(JqTok {
            kind,
            ws_before: cur_ws,
        });
    }
    Ok(toks)
}

struct JqParser {
    toks: Vec<JqTok>,
    pos: usize,
}

impl JqParser {
    fn peek(&self) -> Option<&JqTok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<JqTok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn eat(&mut self, expected: &JqTokKind) -> bool {
        if self.peek().is_some_and(|t| &t.kind == expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: &JqTokKind, msg: &str) -> Result<(), String> {
        if self.eat(expected) {
            Ok(())
        } else {
            Err(msg.to_string())
        }
    }

    fn check_height(height: usize) -> Result<usize, String> {
        if height > MAX_JQ_DEPTH {
            Err("jq: filter nesting exceeds maximum depth".into())
        } else {
            Ok(height)
        }
    }

    fn parse_expr(
        &mut self,
        min_bp: u8,
        allow_comma: bool,
        depth: usize,
    ) -> Result<(JqExpr, usize), JqParseError> {
        if depth > MAX_JQ_DEPTH {
            return Err("jq: filter nesting exceeds maximum depth".into());
        }
        let (mut lhs, mut lhs_h) = self.parse_prefix(depth)?;

        while let Some(tok) = self.peek() {
            let (l_bp, r_bp, op_name): (u8, u8, &str) = match &tok.kind {
                JqTokKind::Pipe => (1, 2, "|"),
                JqTokKind::Comma if allow_comma => (3, 4, ","),
                JqTokKind::Alt => (6, 5, "//"),
                JqTokKind::Ident(id) if id == "or" => (7, 8, "or"),
                JqTokKind::Ident(id) if id == "and" => (9, 10, "and"),
                JqTokKind::Eq => (11, 12, "=="),
                JqTokKind::Ne => (11, 12, "!="),
                JqTokKind::Lt => (11, 12, "<"),
                JqTokKind::Le => (11, 12, "<="),
                JqTokKind::Gt => (11, 12, ">"),
                JqTokKind::Ge => (11, 12, ">="),
                JqTokKind::Plus => (13, 14, "+"),
                JqTokKind::Minus => (13, 14, "-"),
                JqTokKind::Star => (15, 16, "*"),
                JqTokKind::Slash => (15, 16, "/"),
                JqTokKind::Percent => (15, 16, "%"),
                JqTokKind::Ident(id) if id == "as" => {
                    return Err(JqParseError::Unsupported("`as` variable bindings / destructuring"));
                }
                _ => break,
            };
            if l_bp < min_bp {
                break;
            }
            self.pos += 1;
            let (rhs, rhs_h) = self.parse_expr(r_bp, allow_comma, depth + 1)?;
            lhs_h = Self::check_height(1 + lhs_h.max(rhs_h))?;
            lhs = match op_name {
                "|" => JqExpr::Pipe(Box::new(lhs), Box::new(rhs)),
                "," => JqExpr::Comma(Box::new(lhs), Box::new(rhs)),
                other => JqExpr::BinOp(other.to_string(), Box::new(lhs), Box::new(rhs)),
            };
        }
        Ok((lhs, lhs_h))
    }

    /// Parses the `\(...)` bodies of an interpolated string token. Each body is
    /// re-tokenized and parsed one level deeper, so nesting stays depth-bounded.
    #[inline(never)]
    fn parse_str_interp(
        &mut self,
        parts: Box<[JqStrPartRaw]>,
        depth: usize,
    ) -> Result<(JqExpr, usize), JqParseError> {
        if depth > MAX_JQ_DEPTH {
            return Err("jq: filter nesting exceeds maximum depth".into());
        }
        let mut out = Vec::with_capacity(parts.len());
        let mut max_child_h = 0usize;
        for part in parts.into_vec() {
            match part {
                JqStrPartRaw::Lit(s) => out.push(JqStrPart::Lit(s)),
                JqStrPartRaw::Expr(raw) => {
                    let toks = tokenize_jq(&raw)?;
                    if toks.is_empty() {
                        return Err("jq: empty string interpolation".into());
                    }
                    let mut sub = JqParser { toks, pos: 0 };
                    let (expr, h) = sub.parse_expr(0, true, depth + 1)?;
                    if sub.pos != sub.toks.len() {
                        return Err("jq: syntax error in string interpolation".into());
                    }
                    max_child_h = max_child_h.max(h);
                    out.push(JqStrPart::Expr(Box::new(expr)));
                }
            }
        }
        Ok((JqExpr::StrInterp(out.into_boxed_slice()), Self::check_height(1 + max_child_h)?))
    }

    /// `."k_\(.id)"` / `.a."k_\(.id)"`: an interpolated key is a dynamic index.
    fn interp_index(
        &mut self,
        parts: Box<[JqStrPartRaw]>,
        depth: usize,
    ) -> Result<(JqExpr, usize), JqParseError> {
        let (key, key_h) = self.parse_str_interp(parts, depth)?;
        let opt = self.eat(&JqTokKind::Question);
        Ok((JqExpr::Index(Box::new(key), opt), Self::check_height(1 + key_h)?))
    }

    #[inline(never)]
    fn parse_dot(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        let Some(next_tok) = self.peek().filter(|t| !t.ws_before) else {
            return Ok((JqExpr::Identity, 1));
        };
        match &next_tok.kind {
            JqTokKind::Ident(name) | JqTokKind::Str(name) => {
                let name = name.clone();
                self.pos += 1;
                let opt = self.eat(&JqTokKind::Question);
                Ok((JqExpr::Field(name, opt), 1))
            }
            JqTokKind::StrInterp(parts) => {
                let parts = parts.clone();
                self.pos += 1;
                self.interp_index(parts, depth)
            }
            _ => Ok((JqExpr::Identity, 1)),
        }
    }

    #[inline(never)]
    fn parse_neg(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        let (rhs, rhs_h) = self.parse_expr(17, true, depth + 1)?;
        match rhs {
            JqExpr::Literal(Value::Number(ref n)) => {
                if n.as_u64() == Some((i64::MAX as u64) + 1) {
                    Ok((JqExpr::Literal(Value::Number(Number::from(i64::MIN))), 1))
                } else if let Some(iv) = n.as_i64().and_then(|x| x.checked_neg()) {
                    Ok((JqExpr::Literal(Value::Number(Number::from(iv))), 1))
                } else if let Some(fv) = n.as_f64().and_then(|x| Number::from_f64(-x)) {
                    Ok((JqExpr::Literal(Value::Number(fv)), 1))
                } else {
                    Ok((JqExpr::Neg(Box::new(rhs)), Self::check_height(1 + rhs_h)?))
                }
            }
            other => Ok((JqExpr::Neg(Box::new(other)), Self::check_height(1 + rhs_h)?)),
        }
    }

    #[inline(never)]
    fn parse_array_ctor(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        if self.eat(&JqTokKind::RBrack) {
            Ok((JqExpr::ArrayCtor(None), 1))
        } else {
            let (inner, inner_h) = self.parse_expr(0, true, depth + 1)?;
            self.expect(&JqTokKind::RBrack, "jq: unmatched '['")?;
            Ok((
                JqExpr::ArrayCtor(Some(Box::new(inner))),
                Self::check_height(1 + inner_h)?,
            ))
        }
    }

    /// Parses an object entry's key (and any shorthand value when `:` is absent).
    /// Outlined with `#[inline(never)]` so `parse_obj_ctor` keeps a tiny debug stack frame
    /// with only one `parse_expr` call slot (critical for 512 KiB / ARM64 stacks).
    #[inline(never)]
    fn parse_obj_key(
        &mut self,
        depth: usize,
    ) -> Result<(JqKey, usize, Option<JqExpr>), JqParseError> {
        let key_tok = self.next().ok_or_else(|| "jq: unmatched '{'".to_string())?;
        match key_tok.kind {
            JqTokKind::LParen => {
                let (k_expr, k_h) = self.parse_expr(0, true, depth + 1)?;
                self.expect(&JqTokKind::RParen, "jq: unmatched '(' in object key")?;
                self.expect(&JqTokKind::Colon, "jq: expected ':' after dynamic object key")?;
                Ok((JqKey::Dynamic(Box::new(k_expr)), k_h, None))
            }
            JqTokKind::Ident(name) | JqTokKind::Str(name) => {
                if self.eat(&JqTokKind::Colon) {
                    Ok((JqKey::Static(name), 0, None))
                } else {
                    Ok((JqKey::Static(name.clone()), 1, Some(JqExpr::Field(name, false))))
                }
            }
            JqTokKind::Var(name) => {
                if self.eat(&JqTokKind::Colon) {
                    // `{$k: v}`: the key is the value of `$k` (must be a string at runtime)
                    Ok((JqKey::Dynamic(Box::new(JqExpr::Var(name))), 0, None))
                } else {
                    Ok((JqKey::Static(name.clone()), 1, Some(JqExpr::Var(name))))
                }
            }
            JqTokKind::StrInterp(parts) => {
                let (k_expr, k_h) = self.parse_str_interp(parts, depth + 1)?;
                self.expect(
                    &JqTokKind::Colon,
                    "jq: expected ':' after interpolated object key",
                )?;
                Ok((JqKey::Dynamic(Box::new(k_expr)), k_h, None))
            }
            _ => Err("jq: expected object key".into()),
        }
    }

    #[inline(never)]
    fn parse_obj_ctor(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        let mut entries = Vec::new();
        let mut max_child_h = 0usize;
        if !self.eat(&JqTokKind::RBrace) {
            loop {
                let (key, k_h, shorthand) = self.parse_obj_key(depth)?;
                let (v_expr, v_h) = match shorthand {
                    Some(v) => (v, 1),
                    None => self.parse_expr(0, false, depth + 1)?,
                };
                max_child_h = max_child_h.max(k_h).max(v_h);
                entries.push((key, v_expr));
                if self.eat(&JqTokKind::Comma) {
                    continue;
                }
                self.expect(&JqTokKind::RBrace, "jq: expected '}' or ',' in object")?;
                break;
            }
        }
        let h = if entries.is_empty() {
            1
        } else {
            Self::check_height(1 + max_child_h)?
        };
        Ok((JqExpr::ObjCtor(entries), h))
    }

    #[inline(never)]
    fn parse_if_expr(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        let mut branches: Vec<(JqExpr, usize, JqExpr, usize)> = Vec::new();
        loop {
            if branches.len() >= MAX_JQ_DEPTH {
                return Err("jq: filter nesting exceeds maximum depth".into());
            }
            let (cond, c_h) = self.parse_expr(0, true, depth + 1)?;
            match self.next() {
                Some(t) if matches!(&t.kind, JqTokKind::Ident(s) if s == "then") => {}
                _ => return Err("jq: expected 'then' in if expression".into()),
            }
            let (then_br, t_h) = self.parse_expr(0, true, depth + 1)?;
            branches.push((cond, c_h, then_br, t_h));
            if self.peek().is_some_and(|t| matches!(&t.kind, JqTokKind::Ident(s) if s == "elif")) {
                self.pos += 1;
                continue;
            }
            break;
        }
        let (mut acc, mut acc_h) = if self
            .peek()
            .is_some_and(|t| matches!(&t.kind, JqTokKind::Ident(s) if s == "else"))
        {
            self.pos += 1;
            self.parse_expr(0, true, depth + 1)?
        } else {
            (JqExpr::Identity, 1)
        };
        match self.next() {
            Some(t) if matches!(&t.kind, JqTokKind::Ident(s) if s == "end") => {}
            _ => return Err("jq: expected 'end' to close if expression".into()),
        }
        for (c, c_h, t, t_h) in branches.into_iter().rev() {
            acc_h = Self::check_height(1 + c_h.max(t_h).max(acc_h))?;
            acc = JqExpr::IfElse(Box::new(c), Box::new(t), Box::new(acc));
        }
        Ok((acc, acc_h))
    }

    #[inline(never)]
    fn parse_ident_expr(&mut self, name: String, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        match name.as_str() {
            "null" => Ok((JqExpr::Literal(Value::Null), 1)),
            "true" => Ok((JqExpr::Literal(Value::Bool(true)), 1)),
            "false" => Ok((JqExpr::Literal(Value::Bool(false)), 1)),
            "empty" => Ok((JqExpr::Empty, 1)),
            "if" => self.parse_if_expr(depth),
            "length" | "keys" | "keys_unsorted" | "values" | "type" | "reverse" | "unique"
            | "add" | "min" | "max" | "to_entries" | "from_entries" | "tojson" | "fromjson"
            | "tonumber" | "tostring" | "not" | "sort" | "ascii_downcase" | "ascii_upcase" => {
                Ok((JqExpr::Builtin(name, None), 1))
            }
            "first" | "last" | "any" | "all" | "flatten" => {
                if self.eat(&JqTokKind::LParen) {
                    let (arg, arg_h) = self.parse_expr(0, true, depth + 1)?;
                    self.expect(&JqTokKind::RParen, &format!("jq: unmatched '(' in '{name}'"))?;
                    Ok((
                        JqExpr::Builtin(name, Some(Box::new(arg))),
                        Self::check_height(1 + arg_h)?,
                    ))
                } else {
                    Ok((JqExpr::Builtin(name, None), 1))
                }
            }
            "select" | "map" | "sort_by" | "group_by" | "has" | "contains"
            | "startswith" | "endswith" | "test" | "split" | "join" | "ltrimstr" | "rtrimstr" => {
                self.expect(&JqTokKind::LParen, &format!("jq: '{name}' requires '(...)' argument"))?;
                let (arg, arg_h) = self.parse_expr(0, true, depth + 1)?;
                self.expect(&JqTokKind::RParen, &format!("jq: unmatched '(' in '{name}'"))?;
                Ok((
                    JqExpr::Builtin(name, Some(Box::new(arg))),
                    Self::check_height(1 + arg_h)?,
                ))
            }
            "reduce" | "foreach" => Err(JqParseError::Unsupported("`reduce` / `foreach`")),
            "try" | "catch" => Err(JqParseError::Unsupported("`try` / `catch`")),
            "def" => Err(JqParseError::Unsupported("function definitions (`def`)")),
            "label" | "break" | "import" | "include" | "module" => Err(JqParseError::Unsupported(
                "`label` / `break` / `import` / `include` / `module`",
            )),
            "then" | "elif" | "else" | "end" | "as" | "and" | "or" => {
                Err(format!("jq: syntax error: unexpected keyword '{name}'").into())
            }
            _ => Err(JqParseError::Unsupported(JQ_UNSUPPORTED_FUNCTION)),
        }
    }

    #[inline(never)]
    fn parse_postfix_brack(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        if self.eat(&JqTokKind::RBrack) {
            let opt = self.eat(&JqTokKind::Question);
            Ok((JqExpr::Iter(opt), 1))
        } else if self.eat(&JqTokKind::Colon) {
            let (end_e, end_h) = if self.peek().is_some_and(|t| t.kind == JqTokKind::RBrack) {
                (None, 0)
            } else {
                let (e, h) = self.parse_expr(0, true, depth + 1)?;
                (Some(Box::new(e)), h)
            };
            self.expect(&JqTokKind::RBrack, "jq: unmatched '['")?;
            let opt = self.eat(&JqTokKind::Question);
            Ok((JqExpr::Slice(None, end_e, opt), Self::check_height(1 + end_h)?))
        } else {
            let (idx_e, idx_h) = self.parse_expr(0, true, depth + 1)?;
            if self.eat(&JqTokKind::Colon) {
                let (end_e, end_h) = if self.peek().is_some_and(|t| t.kind == JqTokKind::RBrack) {
                    (None, 0)
                } else {
                    let (e, h) = self.parse_expr(0, true, depth + 1)?;
                    (Some(Box::new(e)), h)
                };
                self.expect(&JqTokKind::RBrack, "jq: unmatched '['")?;
                let opt = self.eat(&JqTokKind::Question);
                Ok((
                    JqExpr::Slice(Some(Box::new(idx_e)), end_e, opt),
                    Self::check_height(1 + idx_h.max(end_h))?,
                ))
            } else {
                self.expect(&JqTokKind::RBrack, "jq: unmatched '['")?;
                let opt = self.eat(&JqTokKind::Question);
                Ok((JqExpr::Index(Box::new(idx_e), opt), Self::check_height(1 + idx_h)?))
            }
        }
    }

    #[inline(never)]
    fn parse_postfix_dot(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        let field_tok = self.next().ok_or_else(|| "jq: trailing '.' in path".to_string())?;
        if field_tok.ws_before {
            return Err("jq: unexpected whitespace after '.'".into());
        }
        match field_tok.kind {
            JqTokKind::Ident(n) | JqTokKind::Str(n) => {
                let opt = self.eat(&JqTokKind::Question);
                Ok((JqExpr::Field(n, opt), 1))
            }
            JqTokKind::StrInterp(parts) => self.interp_index(parts, depth),
            _ => Err("jq: expected field name after '.'".into()),
        }
    }

    #[inline(never)]
    fn parse_non_paren(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        let tok = self.next().ok_or_else(|| "jq: unexpected end of filter".to_string())?;
        match tok.kind {
            JqTokKind::Dot => self.parse_dot(depth),
            JqTokKind::Minus => self.parse_neg(depth),
            JqTokKind::LBrack => self.parse_array_ctor(depth),
            JqTokKind::LBrace => self.parse_obj_ctor(depth),
            JqTokKind::Int(i) => Ok((JqExpr::Literal(Value::Number(Number::from(i))), 1)),
            JqTokKind::UInt(u) => Ok((JqExpr::Literal(Value::Number(Number::from(u))), 1)),
            JqTokKind::Float(f) => {
                let num = Number::from_f64(f).ok_or_else(|| "jq: invalid float".to_string())?;
                Ok((JqExpr::Literal(Value::Number(num)), 1))
            }
            JqTokKind::Str(s) => Ok((JqExpr::Literal(Value::String(s)), 1)),
            JqTokKind::StrInterp(parts) => self.parse_str_interp(parts, depth),
            JqTokKind::Var(name) => {
                // `$x?`: a variable lookup cannot raise, so `?` is a no-op
                self.eat(&JqTokKind::Question);
                Ok((JqExpr::Var(name), 1))
            }
            JqTokKind::Ident(name) if name == "if" => self.parse_if_expr(depth),
            JqTokKind::Ident(name) => self.parse_ident_expr(name, depth),
            _ => Err("jq: syntax error in filter".into()),
        }
    }

    #[inline(never)]
    fn parse_postfix_loop(
        &mut self,
        mut expr: JqExpr,
        mut expr_h: usize,
        depth: usize,
    ) -> Result<(JqExpr, usize), JqParseError> {
        // Postfix chaining: `[...]`, `.field`, `.field?`, `[]?`
        while let Some(next_tok) = self.peek() {
            match &next_tok.kind {
                JqTokKind::LBrack => {
                    self.pos += 1;
                    let (mut stage, stage_h) = self.parse_postfix_brack(depth)?;
                    if matches!(expr, JqExpr::Identity) {
                        expr = stage;
                        expr_h = stage_h;
                    } else {
                        expr_h = Self::check_height(1 + expr_h.max(stage_h))?;
                        expr = if let JqExpr::Index(ref mut key, opt) = stage {
                            let k = std::mem::replace(key.as_mut(), JqExpr::Empty);
                            JqExpr::Lookup(Box::new((expr, k)), opt)
                        } else {
                            JqExpr::Pipe(Box::new(expr), Box::new(stage))
                        };
                    }
                }
                JqTokKind::Dot if !next_tok.ws_before => {
                    self.pos += 1;
                    let (mut stage, stage_h) = self.parse_postfix_dot(depth)?;
                    if matches!(expr, JqExpr::Identity) {
                        expr = stage;
                        expr_h = stage_h;
                    } else {
                        expr_h = Self::check_height(1 + expr_h.max(stage_h))?;
                        expr = if let JqExpr::Index(ref mut key, opt) = stage {
                            let k = std::mem::replace(key.as_mut(), JqExpr::Empty);
                            JqExpr::Lookup(Box::new((expr, k)), opt)
                        } else {
                            JqExpr::Pipe(Box::new(expr), Box::new(stage))
                        };
                    }
                }
                _ => break,
            }
        }
        Ok((expr, expr_h))
    }

    fn parse_prefix(&mut self, depth: usize) -> Result<(JqExpr, usize), JqParseError> {
        if depth > MAX_JQ_DEPTH {
            return Err("jq: filter nesting exceeds maximum depth".into());
        }
        let (expr, expr_h) = if self.eat(&JqTokKind::LParen) {
            let inner = self.parse_expr(0, true, depth + 1)?;
            self.expect(&JqTokKind::RParen, "jq: unmatched '('")?;
            inner
        } else {
            self.parse_non_paren(depth)?
        };
        let (expr, expr_h) = if matches!(
            self.peek(),
            Some(t) if t.kind == JqTokKind::LBrack || (t.kind == JqTokKind::Dot && !t.ws_before)
        ) {
            self.parse_postfix_loop(expr, expr_h, depth)?
        } else {
            (expr, expr_h)
        };
        // `.a?`, `.[]?`, `.[0]?` and `$x?` consume their own `?`; one left over is jq's
        // generic error-suppression postfix (`keys?`, `(.a | tonumber)?`).
        if self.peek().is_some_and(|t| t.kind == JqTokKind::Question) {
            return Err(JqParseError::Unsupported(
                "postfix `?` error suppression on expressions",
            ));
        }
        Ok((expr, expr_h))
    }
}

fn parse_jq_expr(raw: &str) -> Result<JqExpr, JqParseError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("jq: empty filter".into());
    }
    let toks = tokenize_jq(trimmed)?;
    if toks.is_empty() {
        return Err("jq: empty filter".into());
    }
    let mut parser = JqParser { toks, pos: 0 };
    let (expr, _height) = parser.parse_expr(0, true, 0)?;
    if parser.pos < parser.toks.len() {
        return Err("jq: unexpected trailing tokens in filter".into());
    }
    Ok(expr)
}

fn jq_truthy(v: &Value) -> bool {
    !matches!(v, Value::Null | Value::Bool(false))
}

/// `tostring` / string-interpolation rendering: strings verbatim, everything else as JSON.
fn jq_value_to_string(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        _ => serde_json::to_string(v).unwrap_or_default(),
    }
}

fn jq_num_to_i128(n: &Number) -> Option<i128> {
    if let Some(i) = n.as_i64() {
        Some(i as i128)
    } else {
        n.as_u64().map(|u| u as i128)
    }
}

fn jq_i128_to_number(v: i128) -> Value {
    if let Ok(i) = i64::try_from(v) {
        Value::Number(Number::from(i))
    } else if let Ok(u) = u64::try_from(v) {
        Value::Number(Number::from(u))
    } else {
        Number::from_f64(v as f64)
            .map(Value::Number)
            .unwrap_or(Value::Null)
    }
}

fn jq_cmp_int_f64(iv: i128, f: f64) -> std::cmp::Ordering {
    if f.is_nan() {
        return std::cmp::Ordering::Greater;
    }
    if f.is_infinite() {
        return if f.is_sign_positive() {
            std::cmp::Ordering::Less
        } else {
            std::cmp::Ordering::Greater
        };
    }
    // Exact integer range of i128 covered by f64 bounds [-2^63, 2^64)
    if f < -9223372036854775808.0 {
        return std::cmp::Ordering::Greater;
    }
    if f >= 18446744073709551616.0 {
        return std::cmp::Ordering::Less;
    }
    let fl = f.floor() as i128;
    if f.fract() == 0.0 {
        iv.cmp(&fl)
    } else if iv <= fl {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Greater
    }
}

fn jq_num_cmp(x: &Number, y: &Number) -> std::cmp::Ordering {
    match (jq_num_to_i128(x), jq_num_to_i128(y)) {
        (Some(ix), Some(iy)) => ix.cmp(&iy),
        (Some(ix), None) => jq_cmp_int_f64(ix, y.as_f64().unwrap_or(0.0)),
        (None, Some(iy)) => jq_cmp_int_f64(iy, x.as_f64().unwrap_or(0.0)).reverse(),
        (None, None) => x
            .as_f64()
            .unwrap_or(0.0)
            .total_cmp(&y.as_f64().unwrap_or(0.0)),
    }
}

fn jq_num_eq(x: &Number, y: &Number) -> bool {
    match (jq_num_to_i128(x), jq_num_to_i128(y)) {
        (Some(ix), Some(iy)) => ix == iy,
        (Some(ix), None) => {
            let f = y.as_f64().unwrap_or(f64::NAN);
            !f.is_nan() && jq_cmp_int_f64(ix, f) == std::cmp::Ordering::Equal
        }
        (None, Some(iy)) => {
            let f = x.as_f64().unwrap_or(f64::NAN);
            !f.is_nan() && jq_cmp_int_f64(iy, f) == std::cmp::Ordering::Equal
        }
        (None, None) => x.as_f64().unwrap_or(f64::NAN) == y.as_f64().unwrap_or(f64::NAN),
    }
}

fn jq_type_rank(v: &Value) -> u8 {
    match v {
        Value::Null => 0,
        Value::Bool(false) => 1,
        Value::Bool(true) => 2,
        Value::Number(_) => 3,
        Value::String(_) => 4,
        Value::Array(_) => 5,
        Value::Object(_) => 6,
    }
}

fn jq_val_cmp(a: &Value, b: &Value) -> std::cmp::Ordering {
    jq_val_cmp_depth(a, b, 0)
}

fn jq_val_cmp_depth(a: &Value, b: &Value, depth: usize) -> std::cmp::Ordering {
    let ra = jq_type_rank(a);
    let rb = jq_type_rank(b);
    if ra != rb {
        return ra.cmp(&rb);
    }
    if depth > MAX_JQ_DEPTH {
        return std::cmp::Ordering::Equal;
    }
    match (a, b) {
        (Value::Null, Value::Null) | (Value::Bool(_), Value::Bool(_)) => std::cmp::Ordering::Equal,
        (Value::Number(x), Value::Number(y)) => jq_num_cmp(x, y),
        (Value::String(x), Value::String(y)) => x.cmp(y),
        (Value::Array(ax), Value::Array(ay)) => {
            for (x, y) in ax.iter().zip(ay.iter()) {
                let ord = jq_val_cmp_depth(x, y, depth + 1);
                if ord != std::cmp::Ordering::Equal {
                    return ord;
                }
            }
            ax.len().cmp(&ay.len())
        }
        (Value::Object(ox), Value::Object(oy)) => {
            let mut kx: Vec<&str> = ox.keys().map(String::as_str).collect();
            let mut ky: Vec<&str> = oy.keys().map(String::as_str).collect();
            kx.sort_unstable();
            ky.sort_unstable();
            let kord = kx.cmp(&ky);
            if kord != std::cmp::Ordering::Equal {
                return kord;
            }
            for k in kx {
                if let (Some(vx), Some(vy)) = (ox.get(k), oy.get(k)) {
                    let ord = jq_val_cmp_depth(vx, vy, depth + 1);
                    if ord != std::cmp::Ordering::Equal {
                        return ord;
                    }
                }
            }
            std::cmp::Ordering::Equal
        }
        _ => std::cmp::Ordering::Equal,
    }
}

fn jq_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Number(x), Value::Number(y)) => jq_num_eq(x, y),
        (Value::String(x), Value::String(y)) => x == y,
        (Value::Array(ax), Value::Array(ay)) => {
            ax.len() == ay.len() && ax.iter().zip(ay.iter()).all(|(x, y)| jq_eq(x, y))
        }
        (Value::Object(ox), Value::Object(oy)) => {
            ox.len() == oy.len()
                && ox
                    .iter()
                    .all(|(k, vx)| oy.get(k).is_some_and(|vy| jq_eq(vx, vy)))
        }
        _ => false,
    }
}

fn jq_contains(hay: &Value, needle: &Value) -> bool {
    match (hay, needle) {
        (Value::String(h), Value::String(n)) => h.contains(n.as_str()),
        (Value::Array(ha), Value::Array(na)) => na
            .iter()
            .all(|n_elem| ha.iter().any(|h_elem| jq_contains(h_elem, n_elem))),
        (Value::Object(ho), Value::Object(no)) => no
            .iter()
            .all(|(k, nv)| ho.get(k).is_some_and(|hv| jq_contains(hv, nv))),
        _ => jq_eq(hay, needle),
    }
}

fn jq_eval_binop(op: &str, lv: &Value, rv: &Value) -> Result<Value, String> {
    match op {
        "==" => Ok(Value::Bool(jq_eq(lv, rv))),
        "!=" => Ok(Value::Bool(!jq_eq(lv, rv))),
        "<" => Ok(Value::Bool(jq_val_cmp(lv, rv) == std::cmp::Ordering::Less)),
        "<=" => Ok(Value::Bool(jq_val_cmp(lv, rv) != std::cmp::Ordering::Greater)),
        ">" => Ok(Value::Bool(jq_val_cmp(lv, rv) == std::cmp::Ordering::Greater)),
        ">=" => Ok(Value::Bool(jq_val_cmp(lv, rv) != std::cmp::Ordering::Less)),
        "+" => match (lv, rv) {
            (Value::Number(a), Value::Number(b)) => {
                if let (Some(ia), Some(ib)) = (jq_num_to_i128(a), jq_num_to_i128(b)) {
                    if let Some(s) = ia.checked_add(ib) {
                        return Ok(jq_i128_to_number(s));
                    }
                }
                Ok(Number::from_f64(a.as_f64().unwrap_or(0.0) + b.as_f64().unwrap_or(0.0))
                    .map(Value::Number)
                    .unwrap_or(Value::Null))
            }
            (Value::String(a), Value::String(b)) => Ok(Value::String(format!("{a}{b}"))),
            (Value::Array(a), Value::Array(b)) => {
                let mut c = a.clone();
                c.extend(b.clone());
                Ok(Value::Array(c))
            }
            (Value::Object(a), Value::Object(b)) => {
                let mut c = (**a).clone();
                for (k, v) in b.iter() {
                    c.insert(k.clone(), v.clone());
                }
                Ok(Value::Object(Box::new(c)))
            }
            (Value::Null, x) | (x, Value::Null) => Ok(x.clone()),
            _ => Err(format!(
                "jq: {} and {} cannot be added",
                jq_type_name(lv),
                jq_type_name(rv)
            )),
        },
        "-" => match (lv, rv) {
            (Value::Number(a), Value::Number(b)) => {
                if let (Some(ia), Some(ib)) = (jq_num_to_i128(a), jq_num_to_i128(b)) {
                    if let Some(s) = ia.checked_sub(ib) {
                        return Ok(jq_i128_to_number(s));
                    }
                }
                Ok(Number::from_f64(a.as_f64().unwrap_or(0.0) - b.as_f64().unwrap_or(0.0))
                    .map(Value::Number)
                    .unwrap_or(Value::Null))
            }
            (Value::Array(a), Value::Array(b)) => Ok(Value::Array(
                a.iter()
                    .filter(|x| !b.iter().any(|y| jq_eq(x, y)))
                    .cloned()
                    .collect(),
            )),
            _ => Err(format!(
                "jq: {} and {} cannot be subtracted",
                jq_type_name(lv),
                jq_type_name(rv)
            )),
        },
        "*" => match (lv, rv) {
            (Value::Number(a), Value::Number(b)) => {
                if let (Some(ia), Some(ib)) = (jq_num_to_i128(a), jq_num_to_i128(b)) {
                    if let Some(s) = ia.checked_mul(ib) {
                        return Ok(jq_i128_to_number(s));
                    }
                }
                Ok(Number::from_f64(a.as_f64().unwrap_or(0.0) * b.as_f64().unwrap_or(0.0))
                    .map(Value::Number)
                    .unwrap_or(Value::Null))
            }
            (Value::String(s), Value::Number(n)) | (Value::Number(n), Value::String(s)) => {
                let count = n.as_i64().unwrap_or(0);
                if count <= 0 {
                    Ok(Value::Null)
                } else {
                    let reps = (count as usize).min(1_000_000);
                    Ok(Value::String(s.repeat(reps)))
                }
            }
            _ => Err(format!(
                "jq: {} and {} cannot be multiplied",
                jq_type_name(lv),
                jq_type_name(rv)
            )),
        },
        "/" => match (lv, rv) {
            (Value::Number(a), Value::Number(b)) => {
                let d = b.as_f64().unwrap_or(0.0);
                if d == 0.0 {
                    return Err("jq: division by zero".into());
                }
                if let (Some(ia), Some(ib)) = (jq_num_to_i128(a), jq_num_to_i128(b)) {
                    if ib != 0 && ia % ib == 0 {
                        if let Some(q) = ia.checked_div(ib) {
                            return Ok(jq_i128_to_number(q));
                        }
                    }
                }
                Ok(Number::from_f64(a.as_f64().unwrap_or(0.0) / d)
                    .map(Value::Number)
                    .unwrap_or(Value::Null))
            }
            _ => Err(format!(
                "jq: {} and {} cannot be divided",
                jq_type_name(lv),
                jq_type_name(rv)
            )),
        },
        "%" => match (lv, rv) {
            (Value::Number(a), Value::Number(b)) => {
                let ia = a
                    .as_i64()
                    .or_else(|| a.as_f64().map(|f| f as i64))
                    .unwrap_or(0);
                let ib = b
                    .as_i64()
                    .or_else(|| b.as_f64().map(|f| f as i64))
                    .unwrap_or(0);
                if ib == 0 {
                    return Err("jq: modulo by zero".into());
                }
                Ok(Value::Number(Number::from(ia.wrapping_rem(ib))))
            }
            _ => Err(format!(
                "jq: {} and {} cannot be modulo'd",
                jq_type_name(lv),
                jq_type_name(rv)
            )),
        },
        _ => Err(format!("jq: unsupported operator '{op}'")),
    }
}

fn validate_jq_vars(expr: &JqExpr, vars: &HashMap<String, Value>) -> Result<(), JqParseError> {
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        match node {
            JqExpr::Var(name) => {
                if !vars.contains_key(name) {
                    // jq's own predefined variables are features, not typos.
                    if matches!(name.as_str(), "ENV" | "__loc__" | "__prog_args") {
                        return Err(JqParseError::Unsupported("`$ENV` / `$__loc__` built-in variables"));
                    }
                    return Err(format!("jq: ${name} is not defined").into());
                }
            }
            JqExpr::Identity
            | JqExpr::Empty
            | JqExpr::Literal(_)
            | JqExpr::Field(_, _)
            | JqExpr::Iter(_) => {}
            JqExpr::Pipe(a, b) | JqExpr::Comma(a, b) | JqExpr::BinOp(_, a, b) => {
                stack.push(b);
                stack.push(a);
            }
            JqExpr::Index(a, _) | JqExpr::Neg(a) => stack.push(a),
            JqExpr::Lookup(pair, _) => {
                stack.push(&pair.1);
                stack.push(&pair.0);
            }
            JqExpr::Slice(a, b, _) => {
                if let Some(x) = b {
                    stack.push(x);
                }
                if let Some(x) = a {
                    stack.push(x);
                }
            }
            JqExpr::Builtin(_, opt) | JqExpr::ArrayCtor(opt) => {
                if let Some(x) = opt {
                    stack.push(x);
                }
            }
            JqExpr::ObjCtor(entries) => {
                for (k, v) in entries.iter().rev() {
                    stack.push(v);
                    if let JqKey::Dynamic(ke) = k {
                        stack.push(ke);
                    }
                }
            }
            JqExpr::IfElse(c, t, e) => {
                stack.push(e);
                stack.push(t);
                stack.push(c);
            }
            JqExpr::StrInterp(parts) => {
                for p in parts.iter().rev() {
                    if let JqStrPart::Expr(e) = p {
                        stack.push(e);
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
fn eval_jq(expr: &JqExpr, input: &Value, abort: &AtomicBool) -> Result<Vec<Value>, String> {
    eval_jq_with_vars(expr, input, &HashMap::new(), abort)
}

fn eval_jq_with_vars(
    expr: &JqExpr,
    input: &Value,
    vars: &HashMap<String, Value>,
    abort: &AtomicBool,
) -> Result<Vec<Value>, String> {
    eval_jq_depth(expr, input, 0, vars, abort)
}

fn jq_index_into(
    target: &Value,
    key: &Value,
    opt: bool,
    out: &mut Vec<Value>,
) -> Result<(), String> {
    match (target, key) {
        (Value::Array(arr), Value::Number(n)) => {
            let Some(idx) = n.as_i64().map(|x| x as isize) else {
                if opt {
                    return Ok(());
                }
                return Err("jq: invalid array index".into());
            };
            let len = arr.len() as isize;
            let norm = if idx < 0 { len + idx } else { idx };
            if norm >= 0 && (norm as usize) < arr.len() {
                out.push(arr[norm as usize].clone());
            } else {
                out.push(Value::Null);
            }
        }
        (Value::Object(m), Value::String(s)) => {
            out.push(m.get(s).cloned().unwrap_or(Value::Null));
        }
        (Value::Null, _) => out.push(Value::Null),
        _ if opt => {}
        _ => {
            return Err(format!(
                "jq: cannot index {} with {}",
                jq_type_name(target),
                jq_type_name(key)
            ));
        }
    }
    Ok(())
}

fn eval_jq_depth(
    expr: &JqExpr,
    input: &Value,
    depth: usize,
    vars: &HashMap<String, Value>,
    abort: &AtomicBool,
) -> Result<Vec<Value>, String> {
    if abort.load(Ordering::Relaxed) {
        return Err("jq: aborted".into());
    }
    if depth > MAX_JQ_DEPTH {
        return Err("jq: evaluation exceeded maximum recursion depth".into());
    }
    match expr {
        JqExpr::Identity => Ok(vec![input.clone()]),
        JqExpr::Empty => Ok(Vec::new()),
        JqExpr::Literal(v) => Ok(vec![v.clone()]),
        JqExpr::StrInterp(parts) => {
            // Cartesian product over every part's outputs; earlier parts vary slowest,
            // matching this evaluator's binary operators.
            let mut acc = vec![String::new()];
            for part in parts.as_ref() {
                match part {
                    JqStrPart::Lit(s) => {
                        for a in &mut acc {
                            a.push_str(s);
                        }
                    }
                    JqStrPart::Expr(sub) => {
                        let vals = eval_jq_depth(sub, input, depth + 1, vars, abort)?;
                        if vals.is_empty() {
                            return Ok(Vec::new());
                        }
                        if let [only] = vals.as_slice() {
                            let s = jq_value_to_string(only);
                            for a in &mut acc {
                                a.push_str(&s);
                            }
                        } else {
                            let rendered: Vec<String> = vals.iter().map(jq_value_to_string).collect();
                            let mut next = Vec::with_capacity(acc.len().saturating_mul(rendered.len()));
                            for a in &acc {
                                if abort.load(Ordering::Relaxed) {
                                    return Err("jq: aborted".into());
                                }
                                for r in &rendered {
                                    let mut s = String::with_capacity(a.len() + r.len());
                                    s.push_str(a);
                                    s.push_str(r);
                                    next.push(s);
                                }
                            }
                            acc = next;
                        }
                    }
                }
            }
            Ok(acc.into_iter().map(Value::String).collect())
        }
        JqExpr::Var(name) => vars
            .get(name)
            .cloned()
            .map(|v| vec![v])
            .ok_or_else(|| format!("jq: ${name} is not defined")),
        JqExpr::Neg(sub) => {
            let vals = eval_jq_depth(sub, input, depth + 1, vars, abort)?;
            let mut out = Vec::with_capacity(vals.len());
            for v in vals {
                match v {
                    Value::Number(n) => {
                        if n.as_u64() == Some((i64::MAX as u64) + 1) {
                            out.push(Value::Number(Number::from(i64::MIN)));
                        } else if let Some(iv) = n.as_i64().and_then(|x| x.checked_neg()) {
                            out.push(Value::Number(Number::from(iv)));
                        } else if let Some(fv) = n.as_f64().and_then(|x| Number::from_f64(-x)) {
                            out.push(Value::Number(fv));
                        } else {
                            out.push(Value::Null);
                        }
                    }
                    other => {
                        return Err(format!("jq: {} cannot be negated", jq_type_name(&other)));
                    }
                }
            }
            Ok(out)
        }
        JqExpr::Pipe(l, r) => {
            let mid = eval_jq_depth(l, input, depth + 1, vars, abort)?;
            let mut out = Vec::new();
            for m in mid {
                if abort.load(Ordering::Relaxed) {
                    return Err("jq: aborted".into());
                }
                out.append(&mut eval_jq_depth(r, &m, depth + 1, vars, abort)?);
            }
            Ok(out)
        }
        JqExpr::Comma(l, r) => {
            let mut out = eval_jq_depth(l, input, depth + 1, vars, abort)?;
            out.append(&mut eval_jq_depth(r, input, depth + 1, vars, abort)?);
            Ok(out)
        }
        JqExpr::Field(name, opt) => match input {
            Value::Object(m) => Ok(vec![m.get(name).cloned().unwrap_or(Value::Null)]),
            Value::Null => Ok(vec![Value::Null]),
            _ if *opt => Ok(Vec::new()),
            _ => Err(format!(
                "jq: cannot index {} with string \"{name}\"",
                jq_type_name(input)
            )),
        },
        JqExpr::Index(idx_expr, opt) => {
            let idxs = eval_jq_depth(idx_expr, input, depth + 1, vars, abort)?;
            let mut out = Vec::with_capacity(idxs.len());
            for k in &idxs {
                jq_index_into(input, k, *opt, &mut out)?;
            }
            Ok(out)
        }
        JqExpr::Lookup(pair, opt) => {
            let (target_expr, key_expr) = pair.as_ref();
            let targets = eval_jq_depth(target_expr, input, depth + 1, vars, abort)?;
            let keys = eval_jq_depth(key_expr, input, depth + 1, vars, abort)?;
            let mut out = Vec::with_capacity(targets.len().saturating_mul(keys.len()));
            for t in &targets {
                for k in &keys {
                    jq_index_into(t, k, *opt, &mut out)?;
                }
            }
            Ok(out)
        }
        JqExpr::Slice(s_expr, e_expr, opt) => {
            let s = match s_expr {
                Some(se) => {
                    let vals = eval_jq_depth(se, input, depth + 1, vars, abort)?;
                    let Some(v) = vals.into_iter().next() else {
                        return Ok(Vec::new());
                    };
                    match v {
                        Value::Null => None,
                        Value::Number(n) => Some(
                            n.as_i64()
                                .map(|x| x as isize)
                                .ok_or_else(|| "jq: bad slice index".to_string())?,
                        ),
                        _ if *opt => return Ok(Vec::new()),
                        _ => return Err("jq: slice bounds must be integers".into()),
                    }
                }
                None => None,
            };
            let e = match e_expr {
                Some(ee) => {
                    let vals = eval_jq_depth(ee, input, depth + 1, vars, abort)?;
                    let Some(v) = vals.into_iter().next() else {
                        return Ok(Vec::new());
                    };
                    match v {
                        Value::Null => None,
                        Value::Number(n) => Some(
                            n.as_i64()
                                .map(|x| x as isize)
                                .ok_or_else(|| "jq: bad slice index".to_string())?,
                        ),
                        _ if *opt => return Ok(Vec::new()),
                        _ => return Err("jq: slice bounds must be integers".into()),
                    }
                }
                None => None,
            };
            match input {
                Value::Array(arr) => {
                    let len = arr.len() as isize;
                    let a = s
                        .map(|x| if x < 0 { (len + x).max(0) } else { x.min(len) })
                        .unwrap_or(0) as usize;
                    let b = e
                        .map(|x| if x < 0 { (len + x).max(0) } else { x.min(len) })
                        .unwrap_or(len) as usize;
                    Ok(vec![Value::Array(if a < b {
                        arr[a..b].to_vec()
                    } else {
                        Vec::new()
                    })])
                }
                Value::String(st) => {
                    let chars: Vec<char> = st.chars().collect();
                    let len = chars.len() as isize;
                    let a = s
                        .map(|x| if x < 0 { (len + x).max(0) } else { x.min(len) })
                        .unwrap_or(0) as usize;
                    let b = e
                        .map(|x| if x < 0 { (len + x).max(0) } else { x.min(len) })
                        .unwrap_or(len) as usize;
                    let sub: String = if a < b {
                        chars[a..b].iter().collect()
                    } else {
                        String::new()
                    };
                    Ok(vec![Value::String(sub)])
                }
                Value::Null => Ok(vec![Value::Null]),
                _ if *opt => Ok(Vec::new()),
                _ => Err(format!("jq: cannot slice {}", jq_type_name(input))),
            }
        }
        JqExpr::Iter(opt) => match input {
            Value::Array(arr) => Ok(arr.clone()),
            Value::Object(m) => Ok(m.values().cloned().collect()),
            _ if *opt => Ok(Vec::new()),
            _ => Err(format!("jq: cannot iterate over {}", jq_type_name(input))),
        },
        JqExpr::ArrayCtor(inner) => {
            let Some(sub) = inner else {
                return Ok(vec![Value::Array(Vec::new())]);
            };
            Ok(vec![Value::Array(eval_jq_depth(sub, input, depth + 1, vars, abort)?)])
        }
        JqExpr::ObjCtor(fields) => {
            let mut objs: Vec<JqMap> = vec![JqMap::new()];
            for (k, v_expr) in fields {
                let key_strs: Vec<String> = match k {
                    JqKey::Static(s) => vec![s.clone()],
                    JqKey::Dynamic(ke) => {
                        let kvals = eval_jq_depth(ke, input, depth + 1, vars, abort)?;
                        let mut ks = Vec::with_capacity(kvals.len());
                        for kv in kvals {
                            match kv {
                                Value::String(s) => ks.push(s),
                                other => {
                                    return Err(format!(
                                        "jq: cannot use {} as object key",
                                        jq_type_name(&other)
                                    ));
                                }
                            }
                        }
                        ks
                    }
                };
                let vals = eval_jq_depth(v_expr, input, depth + 1, vars, abort)?;
                let mut next_objs = Vec::with_capacity(objs.len() * key_strs.len() * vals.len());
                for base in &objs {
                    for ks in &key_strs {
                        for val in &vals {
                            let mut cloned = base.clone();
                            cloned.insert(ks.clone(), val.clone());
                            next_objs.push(cloned);
                        }
                    }
                }
                objs = next_objs;
            }
            Ok(objs.into_iter().map(|m| Value::Object(Box::new(m))).collect())
        }
        JqExpr::BinOp(op, l, r) => {
            if op == "//" {
                let l_vals = eval_jq_depth(l, input, depth + 1, vars, abort)?;
                let truthy: Vec<Value> = l_vals.into_iter().filter(jq_truthy).collect();
                if !truthy.is_empty() {
                    return Ok(truthy);
                }
                return eval_jq_depth(r, input, depth + 1, vars, abort);
            }
            if op == "and" {
                let l_vals = eval_jq_depth(l, input, depth + 1, vars, abort)?;
                let mut out = Vec::new();
                for lv in l_vals {
                    if !jq_truthy(&lv) {
                        out.push(Value::Bool(false));
                    } else {
                        for rv in eval_jq_depth(r, input, depth + 1, vars, abort)? {
                            out.push(Value::Bool(jq_truthy(&rv)));
                        }
                    }
                }
                return Ok(out);
            }
            if op == "or" {
                let l_vals = eval_jq_depth(l, input, depth + 1, vars, abort)?;
                let mut out = Vec::new();
                for lv in l_vals {
                    if jq_truthy(&lv) {
                        out.push(Value::Bool(true));
                    } else {
                        for rv in eval_jq_depth(r, input, depth + 1, vars, abort)? {
                            out.push(Value::Bool(jq_truthy(&rv)));
                        }
                    }
                }
                return Ok(out);
            }
            let l_vals = eval_jq_depth(l, input, depth + 1, vars, abort)?;
            let r_vals = eval_jq_depth(r, input, depth + 1, vars, abort)?;
            let mut out = Vec::with_capacity(l_vals.len() * r_vals.len());
            for lv in &l_vals {
                for rv in &r_vals {
                    out.push(jq_eval_binop(op, lv, rv)?);
                }
            }
            Ok(out)
        }
        JqExpr::Builtin(name, arg) => match name.as_str() {
            "length" => {
                let n = match input {
                    Value::String(s) => s.chars().count(),
                    Value::Array(a) => a.len(),
                    Value::Object(m) => m.len(),
                    Value::Null => 0,
                    Value::Number(n) => {
                        return Ok(vec![Value::Number(n.clone())]);
                    }
                    _ => return Err(format!("jq: {} has no length", jq_type_name(input))),
                };
                Ok(vec![Value::Number(Number::from(n))])
            }
            "keys" => match input {
                Value::Object(m) => {
                    let mut ks: Vec<String> = m.keys().cloned().collect();
                    ks.sort();
                    Ok(vec![Value::Array(ks.into_iter().map(Value::String).collect())])
                }
                Value::Array(a) => Ok(vec![Value::Array(
                    (0..a.len()).map(|i| Value::Number(Number::from(i))).collect(),
                )]),
                _ => Err("jq: keys requires array or object".into()),
            },
            "keys_unsorted" => match input {
                Value::Object(m) => {
                    Ok(vec![Value::Array(m.keys().cloned().map(Value::String).collect())])
                }
                Value::Array(a) => Ok(vec![Value::Array(
                    (0..a.len()).map(|i| Value::Number(Number::from(i))).collect(),
                )]),
                _ => Err("jq: keys_unsorted requires array or object".into()),
            },
            "values" => Ok(if input.is_null() { Vec::new() } else { vec![input.clone()] }),
            "type" => Ok(vec![Value::String(jq_type_name(input).into())]),
            "not" => Ok(vec![Value::Bool(!jq_truthy(input))]),
            "tostring" => Ok(vec![Value::String(jq_value_to_string(input))]),
            "tojson" => Ok(vec![Value::String(serde_json::to_string(input).unwrap_or_default())]),
            "fromjson" => match input {
                Value::String(s) => serde_json::from_str::<Value>(s)
                    .map(|v| vec![v])
                    .map_err(|e| format!("jq: fromjson: cannot parse {s:?} as JSON: {e}")),
                _ => Err(format!("jq: fromjson requires string, got {}", jq_type_name(input))),
            },
            "tonumber" => match input {
                Value::Number(_) => Ok(vec![input.clone()]),
                Value::String(s) => {
                    let t = s.trim();
                    if let Ok(iv) = t.parse::<i64>() {
                        Ok(vec![Value::Number(Number::from(iv))])
                    } else if let Ok(uv) = t.parse::<u64>() {
                        Ok(vec![Value::Number(Number::from(uv))])
                    } else if let Some(num) = t.parse::<f64>().ok().and_then(Number::from_f64) {
                        Ok(vec![Value::Number(num)])
                    } else {
                        Err(format!("jq: cannot convert '{s}' to number"))
                    }
                }
                _ => Err("jq: tonumber failed".into()),
            },
            "reverse" => match input {
                Value::Array(a) => {
                    let mut r = a.clone();
                    r.reverse();
                    Ok(vec![Value::Array(r)])
                }
                _ => Ok(vec![input.clone()]),
            },
            "sort" => match input {
                Value::Array(a) => {
                    let mut r = a.clone();
                    r.sort_by(jq_val_cmp);
                    Ok(vec![Value::Array(r)])
                }
                _ => Ok(vec![input.clone()]),
            },
            "unique" => match input {
                Value::Array(a) => {
                    let mut r = a.clone();
                    r.sort_by(jq_val_cmp);
                    r.dedup_by(|x, y| jq_eq(x, y));
                    Ok(vec![Value::Array(r)])
                }
                _ => Ok(vec![input.clone()]),
            },
            "flatten" => {
                let Value::Array(arr) = input else {
                    return Err(format!("jq: cannot flatten {}", jq_type_name(input)));
                };
                let depths: Vec<Option<usize>> = if let Some(sub) = arg {
                    let dvals = eval_jq_depth(sub, input, depth + 1, vars, abort)?;
                    let mut parsed_depths = Vec::with_capacity(dvals.len());
                    for dv in dvals {
                        let Value::Number(n) = dv else {
                            return Err("jq: flatten depth must be a number".into());
                        };
                        let raw = n
                            .as_i64()
                            .or_else(|| n.as_f64().map(|f| f as i64))
                            .unwrap_or(-1);
                        if raw < 0 {
                            return Err("jq: flatten depth must not be negative".into());
                        }
                        parsed_depths.push(Some(raw as usize));
                    }
                    parsed_depths
                } else {
                    vec![None]
                };
                let mut results = Vec::with_capacity(depths.len());
                for max_d in depths {
                    let mut out = Vec::new();
                    let mut stack: Vec<(usize, &Value)> = arr
                        .iter()
                        .rev()
                        .map(|v| (0usize, v))
                        .collect();
                    while let Some((cur_d, item)) = stack.pop() {
                        if abort.load(Ordering::Relaxed) {
                            return Err("jq: aborted".into());
                        }
                        let can_descend = max_d.is_none_or(|limit| cur_d < limit);
                        if can_descend {
                            if let Value::Array(sub_arr) = item {
                                for child in sub_arr.iter().rev() {
                                    stack.push((cur_d + 1, child));
                                }
                                continue;
                            }
                        }
                        out.push(item.clone());
                    }
                    results.push(Value::Array(out));
                }
                Ok(results)
            }
            "add" => match input {
                Value::Array(a) => {
                    let mut acc = Value::Null;
                    for item in a {
                        acc = jq_eval_binop("+", &acc, item)?;
                    }
                    Ok(vec![acc])
                }
                _ => Err(format!("jq: cannot iterate over {}", jq_type_name(input))),
            },
            "min" => match input {
                Value::Array(a) => Ok(vec![a
                    .iter()
                    .min_by(|x, y| jq_val_cmp(x, y))
                    .cloned()
                    .unwrap_or(Value::Null)]),
                _ => Ok(vec![Value::Null]),
            },
            "max" => match input {
                Value::Array(a) => Ok(vec![a
                    .iter()
                    .max_by(|x, y| jq_val_cmp(x, y))
                    .cloned()
                    .unwrap_or(Value::Null)]),
                _ => Ok(vec![Value::Null]),
            },
            "to_entries" => match input {
                Value::Object(m) => {
                    let items = m
                        .iter()
                        .map(|(k, v)| {
                            let mut obj = JqMap::new();
                            obj.insert("key".into(), Value::String(k.clone()));
                            obj.insert("value".into(), v.clone());
                            Value::Object(Box::new(obj))
                        })
                        .collect();
                    Ok(vec![Value::Array(items)])
                }
                _ => Err("jq: to_entries requires object".into()),
            },
            "from_entries" => match input {
                Value::Array(a) => {
                    let mut m = JqMap::new();
                    for item in a {
                        if let Value::Object(obj) = item {
                            let k = obj
                                .get("key")
                                .or_else(|| obj.get("name"))
                                .and_then(|v| v.as_str())
                                .unwrap_or("");
                            let v = obj.get("value").cloned().unwrap_or(Value::Null);
                            m.insert(k.to_string(), v);
                        }
                    }
                    Ok(vec![Value::Object(Box::new(m))])
                }
                _ => Err("jq: from_entries requires array".into()),
            },
            "select" => {
                let Some(cond) = arg else {
                    return Ok(vec![input.clone()]);
                };
                let conds = eval_jq_depth(cond, input, depth + 1, vars, abort)?;
                let mut out = Vec::new();
                for v in conds {
                    if jq_truthy(&v) {
                        out.push(input.clone());
                    }
                }
                Ok(out)
            }
            "map" => {
                let Some(sub) = arg else {
                    return Ok(vec![input.clone()]);
                };
                let Value::Array(arr) = input else {
                    return Err("jq: map requires array".into());
                };
                let mut out = Vec::new();
                for item in arr {
                    if abort.load(Ordering::Relaxed) {
                        return Err("jq: aborted".into());
                    }
                    out.append(&mut eval_jq_depth(sub, item, depth + 1, vars, abort)?);
                }
                Ok(vec![Value::Array(out)])
            }
            "sort_by" => {
                let Some(sub) = arg else {
                    return Ok(vec![input.clone()]);
                };
                let Value::Array(arr) = input else {
                    return Err("jq: sort_by requires array".into());
                };
                let mut keyed: Vec<(Value, Value)> = Vec::with_capacity(arr.len());
                for item in arr {
                    if abort.load(Ordering::Relaxed) {
                        return Err("jq: aborted".into());
                    }
                    let k = eval_jq_depth(sub, item, depth + 1, vars, abort)?
                        .into_iter()
                        .next()
                        .unwrap_or(Value::Null);
                    keyed.push((k, item.clone()));
                }
                keyed.sort_by(|a, b| jq_val_cmp(&a.0, &b.0));
                Ok(vec![Value::Array(keyed.into_iter().map(|p| p.1).collect())])
            }
            "group_by" => {
                let Some(sub) = arg else {
                    return Ok(vec![input.clone()]);
                };
                let Value::Array(arr) = input else {
                    return Err("jq: group_by requires array".into());
                };
                let mut keyed: Vec<(Value, Value)> = Vec::with_capacity(arr.len());
                for item in arr {
                    if abort.load(Ordering::Relaxed) {
                        return Err("jq: aborted".into());
                    }
                    let k = eval_jq_depth(sub, item, depth + 1, vars, abort)?
                        .into_iter()
                        .next()
                        .unwrap_or(Value::Null);
                    keyed.push((k, item.clone()));
                }
                // Stable sort preserves original element order within each key group.
                keyed.sort_by(|a, b| jq_val_cmp(&a.0, &b.0));
                let mut groups: Vec<Value> = Vec::new();
                let mut cur_key: Option<Value> = None;
                let mut cur_group: Vec<Value> = Vec::new();
                for (k, v) in keyed {
                    let same = cur_key
                        .as_ref()
                        .is_some_and(|pk| jq_val_cmp(pk, &k) == std::cmp::Ordering::Equal);
                    if same {
                        cur_group.push(v);
                    } else {
                        if !cur_group.is_empty() {
                            groups.push(Value::Array(std::mem::take(&mut cur_group)));
                        }
                        cur_key = Some(k);
                        cur_group.push(v);
                    }
                }
                if !cur_group.is_empty() {
                    groups.push(Value::Array(cur_group));
                }
                Ok(vec![Value::Array(groups)])
            }
            "has" => {
                let Some(sub) = arg else {
                    return Ok(vec![Value::Bool(false)]);
                };
                let ks = eval_jq_depth(sub, input, depth + 1, vars, abort)?;
                let mut out = Vec::with_capacity(ks.len());
                for k in ks {
                    let res = match (input, &k) {
                        (Value::Object(m), Value::String(s)) => m.contains_key(s),
                        (Value::Array(a), Value::Number(n)) => n
                            .as_u64()
                            .and_then(|u| usize::try_from(u).ok())
                            .is_some_and(|idx| idx < a.len()),
                        _ => false,
                    };
                    out.push(Value::Bool(res));
                }
                Ok(out)
            }
            "contains" | "startswith" | "endswith" | "test" => {
                let Some(sub) = arg else {
                    return Ok(vec![Value::Bool(false)]);
                };
                let needles = eval_jq_depth(sub, input, depth + 1, vars, abort)?;
                let mut out = Vec::with_capacity(needles.len());
                for needle in needles {
                    if name == "contains" {
                        out.push(Value::Bool(jq_contains(input, &needle)));
                        continue;
                    }
                    let hay = input.as_str().unwrap_or("");
                    let nd = needle.as_str().unwrap_or("");
                    let ok = match name.as_str() {
                        "startswith" => hay.starts_with(nd),
                        "endswith" => hay.ends_with(nd),
                        "test" => jq_regex_test(nd, hay),
                        _ => false,
                    };
                    out.push(Value::Bool(ok));
                }
                Ok(out)
            }
            "ltrimstr" | "rtrimstr" => {
                let Some(sub) = arg else {
                    return Ok(vec![input.clone()]);
                };
                let affixes = eval_jq_depth(sub, input, depth + 1, vars, abort)?;
                Ok(affixes
                    .iter()
                    .map(|affix| match (input, affix) {
                        (Value::String(s), Value::String(a)) => {
                            let trimmed = if name == "ltrimstr" {
                                s.strip_prefix(a.as_str())
                            } else {
                                s.strip_suffix(a.as_str())
                            };
                            trimmed.map_or_else(|| input.clone(), |t| Value::String(t.to_string()))
                        }
                        // jq: non-string input or affix passes the input through unchanged
                        _ => input.clone(),
                    })
                    .collect())
            }
            "ascii_downcase" | "ascii_upcase" => match input {
                Value::String(s) => Ok(vec![Value::String(if name == "ascii_downcase" {
                    s.to_ascii_lowercase()
                } else {
                    s.to_ascii_uppercase()
                })]),
                _ => Err(format!("jq: {name} requires string, got {}", jq_type_name(input))),
            },
            "first" | "last" => {
                let is_first = name == "first";
                if let Some(sub) = arg {
                    let mut iter = eval_jq_depth(sub, input, depth + 1, vars, abort)?.into_iter();
                    let picked = if is_first { iter.next() } else { iter.last() };
                    Ok(picked.into_iter().collect())
                } else if let Value::Array(arr) = input {
                    let picked = if is_first { arr.first() } else { arr.last() };
                    Ok(vec![picked.cloned().unwrap_or(Value::Null)])
                } else {
                    Err(format!("jq: {name} requires array, got {}", jq_type_name(input)))
                }
            }
            "split" | "join" => {
                let Some(sub) = arg else {
                    return Err(format!("jq: {name} requires separator argument"));
                };
                let seps: Vec<String> = eval_jq_depth(sub, input, depth + 1, vars, abort)?
                    .into_iter()
                    .map(|v| match v {
                        Value::String(s) => Ok(s),
                        _ => Err(format!("jq: {name} separator must be a string")),
                    })
                    .collect::<Result<_, _>>()?;
                if name == "split" {
                    let Value::String(s) = input else {
                        return Err(format!("jq: split requires string input, got {}", jq_type_name(input)));
                    };
                    Ok(seps
                        .into_iter()
                        .map(|sep| {
                            let parts: Vec<Value> = if sep.is_empty() {
                                s.chars().map(|c| Value::String(c.to_string())).collect()
                            } else {
                                s.split(&sep).map(|p| Value::String(p.to_string())).collect()
                            };
                            Value::Array(parts)
                        })
                        .collect())
                } else {
                    let Value::Array(arr) = input else {
                        return Err(format!("jq: join requires array input, got {}", jq_type_name(input)));
                    };
                    let pieces: Vec<String> = arr
                        .iter()
                        .map(|item| match item {
                            Value::Null => Ok(String::new()),
                            Value::String(s) => Ok(s.clone()),
                            Value::Bool(b) => Ok(b.to_string()),
                            Value::Number(n) => Ok(n.to_string()),
                            other => Err(format!("jq: cannot join {} element", jq_type_name(other))),
                        })
                        .collect::<Result<_, _>>()?;
                    Ok(seps
                        .into_iter()
                        .map(|sep| Value::String(pieces.join(&sep)))
                        .collect())
                }
            }
            "any" | "all" => {
                let Value::Array(arr) = input else {
                    return Err(format!(
                        "jq: {name} requires array input, got {}",
                        jq_type_name(input)
                    ));
                };
                let is_any = name == "any";
                let mut result = !is_any;
                if let Some(sub) = arg {
                    for item in arr {
                        let vals = eval_jq_depth(sub, item, depth + 1, vars, abort)?;
                        let truthy = vals.iter().any(jq_truthy);
                        if is_any && truthy {
                            result = true;
                            break;
                        }
                        if !is_any && !truthy {
                            result = false;
                            break;
                        }
                    }
                } else {
                    result = if is_any {
                        arr.iter().any(jq_truthy)
                    } else {
                        arr.iter().all(jq_truthy)
                    };
                }
                Ok(vec![Value::Bool(result)])
            }
            _ => Err(format!("jq: unsupported function '{name}'")),
        },
        JqExpr::IfElse(cond, then_br, else_br) => {
            let cond_vals = eval_jq_depth(cond, input, depth + 1, vars, abort)?;
            let mut out = Vec::new();
            for cv in cond_vals {
                let branch = if jq_truthy(&cv) { then_br } else { else_br };
                out.extend(eval_jq_depth(branch, input, depth + 1, vars, abort)?);
            }
            Ok(out)
        }
    }
}

fn jq_type_name(v: &Value) -> &'static str {
    match v {
        Value::Null => "null",
        Value::Bool(_) => "boolean",
        Value::Number(_) => "number",
        Value::String(_) => "string",
        Value::Array(_) => "array",
        Value::Object(_) => "object",
    }
}

// ============================================================================
// Built-in: `outline` (multi-language structural code skeleton)
// ============================================================================

pub struct OutlineCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for OutlineCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                let (c, out, err) = run_outline_sync(&args, &cwd, &ctx);
                if !out.is_empty() {
                    let _ = stdout.write_all(out.as_bytes());
                }
                if !err.is_empty() {
                    let _ = stderr.write_all(err.as_bytes());
                }
                c
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn strip_rust_visibility(s: &str) -> &str {
    if let Some(after) = s.strip_prefix("pub(") {
        if let Some(close) = after.find(')') {
            return after[close + 1..].trim_start();
        }
    }
    if let Some(after) = s.strip_prefix("pub") {
        if after.starts_with(char::is_whitespace) {
            return after.trim_start();
        }
    }
    s
}

fn has_outline_rules(ext: &str) -> bool {
    matches!(
        ext,
        "rs" | "py"
            | "pyi"
            | "ts"
            | "tsx"
            | "js"
            | "jsx"
            | "mjs"
            | "cjs"
            | "luau"
            | "lua"
            | "go"
            | "c"
            | "cpp"
            | "cc"
            | "h"
            | "hpp"
            | "cs"
            | "java"
            | "kt"
            | "kts"
            | "md"
            | "markdown"
    )
}

fn is_markdown_ext(ext: &str) -> bool {
    matches!(ext, "md" | "markdown")
}

fn strip_leading_keywords<'a>(mut s: &'a str, keywords: &[&str]) -> &'a str {
    loop {
        let mut stripped = false;
        for kw in keywords {
            if let Some(after) = s.strip_prefix(kw) {
                if after.starts_with(char::is_whitespace) {
                    s = after.trim_start();
                    stripped = true;
                    break;
                }
            }
        }
        if !stripped {
            return s;
        }
    }
}

/// Consumes one balanced delimiter group (`[...]`, `(...)`, `<...>`) while respecting
/// C-family string literals (including C# verbatim `@"` / raw `"""`), char literals, and comments.
fn cfamily_group_tail(s: &str, open: u8, close: u8) -> Option<&str> {
    let bytes = s.as_bytes();
    let mut depth = 1;
    let mut i = 1;
    while i < bytes.len() {
        let byte = bytes[i];
        i += 1;
        match byte {
            b if b == open => depth += 1,
            b if b == close => {
                depth -= 1;
                if depth == 0 {
                    return Some(&s[i..]);
                }
            }
            b'/' if bytes.get(i) == Some(&b'/') => return None,
            b'/' if bytes.get(i) == Some(&b'*') => {
                i += 1;
                i += s[i..].find("*/")? + 2;
            }
            b'"' | b'\'' => {
                let verbatim = byte == b'"'
                    && bytes[..i - 1]
                        .iter()
                        .rev()
                        .take_while(|&&b| b == b'$' || b == b'@')
                        .any(|&b| b == b'@');
                if !verbatim && byte == b'"' && bytes[i..].starts_with(b"\"\"") {
                    let start = i - 1;
                    i += bytes[i..].iter().take_while(|&&b| b == b'"').count();
                    let delimiter = &s[start..i];
                    i += s[i..].find(delimiter)? + delimiter.len();
                    continue;
                }
                while let Some(&next) = bytes.get(i) {
                    i += 1;
                    if next == byte {
                        if !verbatim || bytes.get(i) != Some(&byte) {
                            break;
                        }
                        i += 1;
                    } else if !verbatim && next == b'\\' {
                        i += 1;
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn cfamily_ident_tail(s: &str) -> Option<&str> {
    static IDENT: std::sync::OnceLock<grep_regex::RegexMatcher> = std::sync::OnceLock::new();
    let ident = IDENT.get_or_init(|| {
        RegexMatcherBuilder::new()
            .build(r"^@?[_\p{L}\p{Nl}][\w\p{Cf}]*")
            .unwrap()
    });
    let end = ident.find(s.as_bytes()).ok()??.end();
    Some(&s[end..])
}

fn strip_at_annotations(mut s: &str) -> &str {
    while let Some(after_at) = s.strip_prefix('@') {
        // Do not strip Java `@interface` declaration keyword.
        if after_at
            .strip_prefix("interface")
            .is_some_and(|t| t.starts_with(char::is_whitespace))
        {
            break;
        }
        let Some(mut tail) = cfamily_ident_tail(after_at) else {
            break;
        };
        while let Some(after_dot) = tail.strip_prefix('.') {
            let Some(next_tail) = cfamily_ident_tail(after_dot) else {
                break;
            };
            tail = next_tail;
        }
        let tail_trim = tail.trim_start();
        if tail_trim.starts_with('(') {
            let Some(after_paren) = cfamily_group_tail(tail_trim, b'(', b')') else {
                break;
            };
            s = after_paren.trim_start();
        } else {
            s = tail_trim;
        }
    }
    s
}

fn cs_delegate_parameter_list(s: &str) -> Option<&str> {
    let mut rest = strip_leading_keywords(s, &["ref", "readonly"]);
    rest = if rest.starts_with('(') {
        cfamily_group_tail(rest, b'(', b')')
    } else {
        cfamily_ident_tail(rest)
    }?;
    loop {
        rest = rest.trim_start();
        rest = match rest.as_bytes().first() {
            Some(b'<') => cfamily_group_tail(rest, b'<', b'>'),
            Some(b'[') => cfamily_group_tail(rest, b'[', b']'),
            Some(b'?' | b'*') => Some(&rest[1..]),
            Some(b'.') => cfamily_ident_tail(rest[1..].trim_start()),
            Some(b':') => cfamily_ident_tail(rest.strip_prefix("::")?.trim_start()),
            _ => break,
        }?;
    }
    let after_name = cfamily_ident_tail(rest)?.trim_start();
    if after_name.starts_with('<') {
        cfamily_group_tail(after_name, b'<', b'>').map(str::trim_start)
    } else {
        Some(after_name)
    }
}

fn is_cs_declaration(line: &str, known_csharp: bool) -> bool {
    const CS_MODS: &[&str] = &[
        "public", "internal", "protected", "private", "static", "sealed", "abstract", "partial",
        "readonly", "unsafe", "file", "new", "ref",
    ];
    let trimmed = line.trim_start();
    if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') || trimmed.starts_with("/*") {
        return false;
    }
    if line.len() - trimmed.len() > 8 {
        return false;
    }
    let mut declaration = trimmed;
    while declaration.starts_with('[') {
        let Some(tail) = cfamily_group_tail(declaration, b'[', b']') else {
            return false;
        };
        declaration = tail.trim_start();
    }
    let body = strip_leading_keywords(declaration, CS_MODS);
    let Some((keyword, rest)) = body.split_once(char::is_whitespace) else {
        return false;
    };
    let rest = rest.trim_start();
    let mut name = rest;
    match keyword {
        "namespace" if body == declaration => {}
        "class" | "struct" | "enum" | "interface" => {}
        "delegate" => {
            return cs_delegate_parameter_list(rest).is_some_and(|params| {
                params.starts_with('(') || (params.is_empty() && (known_csharp || trimmed != body))
            });
        }
        "record" => {
            let (kind, tail) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
            if matches!(kind, "class" | "struct") {
                name = tail.trim_start();
            }
        }
        _ => return false,
    }
    let Some(tail) = cfamily_ident_tail(name) else {
        return false;
    };
    let tail = tail.trim_start();
    if tail.is_empty() {
        return known_csharp || keyword != "record" || trimmed != body || name != rest;
    }
    tail.starts_with(['{', ';', '(', '<', ':'])
        || tail.starts_with("//")
        || tail.starts_with("/*")
        || (keyword == "namespace" && tail.starts_with('.'))
        || tail
            .strip_prefix("where")
            .is_some_and(|s| s.starts_with(char::is_whitespace))
}

fn is_java_declaration(line: &str) -> bool {
    const JAVA_MODS: &[&str] = &[
        "public", "protected", "private", "static", "final", "abstract", "sealed", "non-sealed",
        "strictfp", "synchronized", "native", "default",
    ];
    let trimmed = line.trim_start();
    if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with("/*") || trimmed.starts_with('*') {
        return false;
    }
    if line.len() - trimmed.len() > 8 {
        return false;
    }
    let decl = strip_at_annotations(trimmed);
    let body = strip_leading_keywords(decl, JAVA_MODS);
    let Some((keyword, rest)) = body.split_once(char::is_whitespace) else {
        return false;
    };
    let rest = rest.trim_start();
    match keyword {
        "package" if body == decl => cfamily_ident_tail(rest).is_some(),
        "class" | "interface" | "enum" | "record" | "@interface" => {
            let Some(tail) = cfamily_ident_tail(rest) else {
                return false;
            };
            let tail = tail.trim_start();
            tail.is_empty()
                || tail.starts_with(['{', '(', '<'])
                || tail.starts_with("//")
                || tail.starts_with("/*")
                || tail.starts_with("extends ")
                || tail.starts_with("implements ")
                || tail.starts_with("permits ")
        }
        _ => false,
    }
}

fn is_kotlin_declaration(line: &str) -> bool {
    const KT_MODS: &[&str] = &[
        "public", "private", "protected", "internal", "open", "final", "abstract", "sealed",
        "data", "enum", "inner", "value", "annotation", "expect", "actual", "external", "inline",
        "suspend", "override", "operator", "infix", "tailrec", "companion",
    ];
    let trimmed = line.trim_start();
    if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with("/*") || trimmed.starts_with('*') {
        return false;
    }
    if line.len() - trimmed.len() > 8 {
        return false;
    }
    let decl = strip_at_annotations(trimmed);
    let body = strip_leading_keywords(decl, KT_MODS);
    let Some((keyword, rest)) = body.split_once(char::is_whitespace) else {
        return false;
    };
    let rest = rest.trim_start();
    match keyword {
        "package" if body == decl => cfamily_ident_tail(rest).is_some(),
        "class" | "interface" | "object" | "fun" | "typealias" => {
            // Kotlin generic functions may start with `<T> funName(...)`.
            let after_gen = if keyword == "fun" && rest.starts_with('<') {
                cfamily_group_tail(rest, b'<', b'>').map(str::trim_start)
            } else {
                Some(rest)
            };
            after_gen.and_then(cfamily_ident_tail).is_some()
        }
        _ => false,
    }
}

fn is_markdown_heading(line: &str) -> bool {
    // CommonMark: only up to 3 leading *spaces*; a tab-indented `#` is a code block.
    let trimmed = line.trim_start_matches(' ');
    if line.len() - trimmed.len() > 3 || !trimmed.starts_with('#') {
        return false;
    }
    let hashes = trimmed.bytes().take_while(|&b| b == b'#').count();
    if !(1..=6).contains(&hashes) {
        return false;
    }
    let rest = &trimmed[hashes..];
    rest.starts_with([' ', '\t']) && !rest.trim().is_empty()
}

pub(crate) fn is_outline_line(ext: &str, line: &str) -> bool {
    if is_markdown_ext(ext) {
        return is_markdown_heading(line);
    }
    if ext == "cs" {
        return is_cs_declaration(line, true);
    }
    if ext == "java" {
        return is_java_declaration(line);
    }
    if matches!(ext, "kt" | "kts") {
        return is_kotlin_declaration(line);
    }
    let trimmed = line.trim_start();
    if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') || trimmed.starts_with("--") {
        return false;
    }
    let indent = line.len() - trimmed.len();
    match ext {
        "rs" => {
            if indent > 4 {
                return false;
            }
            let after_vis = strip_rust_visibility(trimmed);
            !after_vis.starts_with("use ")
                && (after_vis.starts_with("fn ")
                    || after_vis.starts_with("async fn ")
                    || after_vis.starts_with("unsafe fn ")
                    || after_vis.starts_with("const fn ")
                    || after_vis.starts_with("async unsafe fn ")
                    || after_vis.starts_with("const unsafe fn ")
                    || after_vis.starts_with("extern ")
                    || after_vis.starts_with("struct ")
                    || after_vis.starts_with("enum ")
                    || after_vis.starts_with("trait ")
                    || after_vis.starts_with("unsafe trait ")
                    || after_vis.starts_with("impl ")
                    || after_vis.starts_with("impl<")
                    || after_vis.starts_with("unsafe impl ")
                    || after_vis.starts_with("unsafe impl<")
                    || after_vis.starts_with("mod ")
                    || after_vis.starts_with("const ")
                    || after_vis.starts_with("static ")
                    || after_vis.starts_with("type ")
                    || after_vis.starts_with("macro_rules! "))
        }
        "py" | "pyi" => {
            indent <= 4
                && (trimmed.starts_with("def ")
                    || trimmed.starts_with("async def ")
                    || trimmed.starts_with("class "))
        }
        "ts" | "tsx" | "js" | "jsx" | "mjs" | "cjs" => {
            indent <= 4
                && (trimmed.starts_with("export ")
                    || trimmed.starts_with("function ")
                    || trimmed.starts_with("async function ")
                    || trimmed.starts_with("class ")
                    || trimmed.starts_with("interface ")
                    || trimmed.starts_with("type ")
                    || trimmed.starts_with("enum ")
                    || trimmed.starts_with("const ") && trimmed.contains("=>"))
        }
        "luau" | "lua" => {
            indent <= 4
                && (trimmed.starts_with("local function ")
                    || trimmed.starts_with("function ")
                    || trimmed.starts_with("export type ")
                    || trimmed.starts_with("type "))
        }
        "go" => {
            indent == 0 && (trimmed.starts_with("func ") || trimmed.starts_with("type "))
        }
        "c" | "cpp" | "cc" | "h" | "hpp" => {
            indent == 0
                && (trimmed.starts_with("class ")
                    || trimmed.starts_with("struct ")
                    || trimmed.starts_with("enum ")
                    || trimmed.starts_with("namespace ")
                    || (!trimmed.starts_with('#') && trimmed.contains('(') && (trimmed.ends_with('{') || trimmed.ends_with(')'))))
        }
        _ => {
            indent == 0
                && (trimmed.starts_with("fn ")
                    || trimmed.starts_with("def ")
                    || trimmed.starts_with("class ")
                    || trimmed.starts_with("function ")
                    || trimmed.starts_with("struct "))
        }
    }
}

pub(crate) fn looks_like_code_symbol(line: &str) -> bool {
    // Keep Markdown `#` headings strictly out of `looks_like_code_symbol` (used by `digest.rs`).
    is_outline_line("rs", line)
        || is_outline_line("py", line)
        || is_outline_line("ts", line)
        || is_outline_line("go", line)
        || is_outline_line("luau", line)
        || is_cs_declaration(line, false)
}

const OUTLINE_SPECS: &[FlagSpec] = &[
    FlagSpec::usize_range("max_lines", Some('n'), Some("max-lines"), 0, usize::MAX),
    FlagSpec::str("match", None, Some("match")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_outline_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
) -> (i32, String, String) {
    let parsed = match PosixArgParser::parse("outline", OUTLINE_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => return (1, String::new(), format!("{e}\n")),
    };
    if parsed.has("help") {
        return (
            0,
            PosixArgParser::format_usage(
                "outline",
                "[OPTIONS] [PATH...]",
                "Print structural code outlines for source files or directories. With --match REGEX, only matching declaration lines count toward --max-lines.",
                OUTLINE_SPECS,
            ),
            String::new(),
        );
    }
    let max_lines: usize = parsed.last_usize("max_lines").unwrap_or(200);
    let matcher = match parsed.last_str("match") {
        Some(pattern) => match RegexMatcherBuilder::new().build(pattern) {
            Ok(m) => Some(m),
            Err(e) => {
                return (
                    1,
                    String::new(),
                    format!("outline: invalid --match regex: {e}\n"),
                )
            }
        },
        None => None,
    };
    let mut targets = parsed.into_positionals();
    if targets.is_empty() {
        targets.push(".".to_string());
    }

    let mut files = Vec::new();
    let mut skipped_ignored = 0usize;
    for t in &targets {
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return (124, String::new(), String::new());
        }
        if crate::shell::fence::is_null_device(t) {
            // `/dev/null` / `NUL`: an empty file has no declarations to outline.
            continue;
        }
        let full = match ctx.resolve_path(cwd, t, PathAccess::Read) {
            Ok(p) => p,
            Err(msg) => return (1, String::new(), format!("{msg}\n")),
        };
        if full.is_file() {
            files.push((full, false, true));
        } else if full.is_dir() {
            let walk_root = canonicalize_clean(&full).unwrap_or_else(|_| full.clone());
            let roots = [walk_root];
            let walk_cfg = WalkConfig {
                roots: &roots,
                cwd,
                standard_filters: true,
                hidden: false,
                no_ignore: false,
                max_depth: None,
                globs: &[],
                types: &[],
            };
            let outcome = match WorkspaceWalk::collect_files(&walk_cfg, ctx, true, false) {
                Ok(o) => o,
                Err(msg) => return (1, String::new(), format!("outline: {msg}\n")),
            };
            if outcome.aborted {
                return (124, String::new(), String::new());
            }
            skipped_ignored += outcome.skipped_ignored;
            for f in outcome.files {
                files.push((f.abs_path, f.watched, false));
            }
        } else {
            return (1, String::new(), format!("outline: {t}: not found\n"));
        }
    }
    if skipped_ignored > 0 {
        ctx.stats.meta.lock().hint = Some(format!("{skipped_ignored} hidden/ignored skipped"));
    }
    files.sort();

    // In directory walks containing source code, skip Markdown files so `CHANGELOG.md` /
    // `README.md` headings do not crowd out code declarations under `--max-lines`; still
    // outline Markdown when passed explicitly (`outline README.md`) or in docs-only dirs.
    let walk_has_code_files = files.iter().any(|(f, _, explicit)| {
        if *explicit {
            return false;
        }
        let ext = f
            .extension()
            .and_then(|e| e.to_str())
            .map(|e| e.to_ascii_lowercase())
            .unwrap_or_default();
        has_outline_rules(&ext) && !is_markdown_ext(&ext)
    });

    let mut out = String::new();
    let mut err = String::new();
    let mut emitted = 0usize;
    let mut truncated = false;
    let mut walk_outline_hit = false;
    let mut explicit_unsupported: Vec<String> = Vec::new();
    let mut walk_unsupported_exts: BTreeSet<String> = BTreeSet::new();
    let cache = workspace_cache::global();
    for (file, watched, explicit) in files {
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return (124, out, String::new());
        }
        let ext = file
            .extension()
            .and_then(|e| e.to_str())
            .map(|e| e.to_ascii_lowercase())
            .unwrap_or_default();
        if !explicit && walk_has_code_files && is_markdown_ext(&ext) {
            continue;
        }
        let supported = has_outline_rules(&ext);
        if truncated && ((explicit && supported) || (!explicit && walk_outline_hit)) {
            continue;
        }
        let bytes = if let Some(b) = watched.then(|| cache.get_cached_bytes(&file)).flatten() {
            if b.len() as u64 > MAX_OUTLINE_FILE_BYTES {
                continue;
            }
            b
        } else {
            if std::fs::metadata(&file).is_ok_and(|m| m.len() > MAX_OUTLINE_FILE_BYTES) {
                continue;
            }
            let Ok(b) = (if watched {
                cache.read_file_for_watched_walk(&file)
            } else {
                cache.read_file_verified(&file)
            }) else {
                continue;
            };
            b
        };
        if memchr::memchr(0, &bytes[..bytes.len().min(8192)]).is_some() {
            continue;
        }
        let decoded = crate::encoding::decode_bytes_smart(&bytes, ctx.fallback_preference(), true);
        ctx.record_lossy_replacements(decoded.invalid_sequences);
        let text = decoded.text.strip_prefix('\u{feff}').unwrap_or(&decoded.text);
        let disp = format_path_display(cwd, &file);
        let mut file_matched_outline = false;
        let is_md = is_markdown_ext(&ext);
        // Shared CommonMark fence rules (indent <= 3 spaces, matching closer, and an
        // info string containing '`' is inline code rather than a fence opener).
        let mut md_fence = crate::digest::FenceTracker::default();
        for (idx, line) in text.lines().enumerate() {
            if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                return (124, out, String::new());
            }
            if is_md && md_fence.feed_line(line) {
                continue;
            }
            if is_outline_line(&ext, line) {
                file_matched_outline = true;
                if !explicit {
                    walk_outline_hit = true;
                }
                if truncated {
                    break;
                }
                let sig = line.trim_end().trim_end_matches('{').trim_end();
                if matcher
                    .as_ref()
                    .is_some_and(|m| !m.is_match(sig.as_bytes()).unwrap_or(false))
                {
                    continue;
                }
                let _ = writeln!(out, "{disp}:{}: {sig}", idx + 1);
                emitted += 1;
                if max_lines > 0 && emitted >= max_lines {
                    truncated = true;
                    break;
                }
            }
        }
        if !file_matched_outline && !supported {
            if explicit {
                let label = if ext.is_empty() {
                    format!("'{disp}'")
                } else {
                    format!(".{ext}")
                };
                if !explicit_unsupported.contains(&label) {
                    explicit_unsupported.push(label);
                }
            } else if !ext.is_empty() {
                walk_unsupported_exts.insert(format!(".{ext}"));
            }
        }
    }
    if truncated {
        let _ = writeln!(out, "... [truncated at {max_lines} outline lines — pass --max-lines 0 for all]");
    }
    for label in &explicit_unsupported {
        let _ = writeln!(err, "outline: no outline rules for {label}");
        walk_unsupported_exts.remove(label);
    }
    if !walk_outline_hit && !walk_unsupported_exts.is_empty() {
        let total = walk_unsupported_exts.len();
        let mut shown: Vec<&str> = walk_unsupported_exts
            .iter()
            .take(8)
            .map(String::as_str)
            .collect();
        if total > 8 {
            shown.push("...");
        }
        let _ = writeln!(err, "outline: no outline rules for {}", shown.join(", "));
    }
    (0, out, err)
}

// ============================================================================
// Built-in: `slice` (multi-file ranged line viewer in 1 call)
// ============================================================================

pub struct SliceCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for SliceCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                let (c, out, err) = run_slice_sync(&args, &cwd, &ctx);
                if !out.is_empty() {
                    let _ = stdout.write_all(out.as_bytes());
                }
                if !err.is_empty() {
                    let _ = stderr.write_all(err.as_bytes());
                }
                c
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn parse_slice_spec(spec: &str, default_ctx: usize) -> Option<(&str, usize, usize)> {
    // Handles Windows paths like `C:/foo/bar.rs:10-20` by scanning from the right!
    let colon = spec.rfind(':')?;
    let path_part = &spec[..colon];
    let range_part = &spec[colon + 1..];
    if range_part.is_empty() || path_part.is_empty() {
        return None;
    }
    if let Some((a, b)) = range_part.split_once('-') {
        let s = a.trim().parse::<usize>().ok()?.max(1);
        let e = if b.trim().is_empty() {
            s.saturating_add(50)
        } else {
            b.trim().parse::<usize>().ok()?.max(s)
        };
        Some((path_part, s, e))
    } else {
        let center = range_part.trim().parse::<usize>().ok()?.max(1);
        Some((
            path_part,
            center.saturating_sub(default_ctx).max(1),
            center.saturating_add(default_ctx),
        ))
    }
}

const SLICE_SPECS: &[FlagSpec] = &[
    FlagSpec::usize_range("context", Some('C'), Some("context"), 0, usize::MAX),
    FlagSpec::flag("no_line_number", Some('N'), Some("no-line-number")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_slice_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
) -> (i32, String, String) {
    let parsed = match PosixArgParser::parse("slice", SLICE_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => return (1, String::new(), format!("{e}\n")),
    };
    if parsed.has("help") {
        return (
            0,
            PosixArgParser::format_usage(
                "slice",
                "[OPTIONS] <file:start-end | file:line> [...]",
                "View line ranges from one or more files.",
                SLICE_SPECS,
            ),
            String::new(),
        );
    }
    let context = parsed.last_usize("context").unwrap_or(10);
    let show_nums = !parsed.has("no_line_number");
    let specs = parsed.into_positionals();

    if specs.is_empty() {
        return (
            1,
            String::new(),
            "slice: usage: slice <file:start-end | file:line> [...]\n".to_string(),
        );
    }

    let mut out = String::new();
    let mut err = String::new();
    let mut code = 0;
    for (idx, raw) in specs.iter().enumerate() {
        let Some((file_str, start_l, end_l)) = parse_slice_spec(raw, context) else {
            err.push_str(&format!(
                "slice: invalid spec '{raw}' (expected file:start-end or file:line)\n"
            ));
            code = 1;
            continue;
        };
        let read = if crate::shell::fence::is_null_device(file_str) {
            // `/dev/null` / `NUL`: an empty file (reported as past EOF), never a path lookup.
            Ok(std::sync::Arc::new(Vec::new()))
        } else {
            let full = match ctx.resolve_path(cwd, file_str, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    err.push_str(&format!("{msg}\n"));
                    code = 1;
                    continue;
                }
            };
            workspace_cache::global().read_file_verified(&full)
        };
        match read {
            Ok(bytes) => {
                if idx > 0 {
                    out.push('\n');
                }
                let decoded =
                    crate::encoding::decode_bytes_smart(&bytes, ctx.fallback_preference(), true);
                ctx.record_lossy_replacements(decoded.invalid_sequences);
                let text = decoded.text;
                let lines: Vec<&str> = text.lines().collect();
                if lines.is_empty() || start_l > lines.len() {
                    out.push_str(&format!(
                        "==> {file_str}:{start_l}-{end_l} (of {}, past EOF) <==\n",
                        lines.len()
                    ));
                    continue;
                }
                let s = start_l;
                let e = end_l.min(lines.len());
                out.push_str(&format!("==> {file_str}:{s}-{e} (of {}) <==\n", lines.len()));
                for lnum in s..=e {
                    let line = lines[lnum - 1].trim_end_matches('\r');
                    if show_nums {
                        out.push_str(&format!("{lnum}: {line}\n"));
                    } else {
                        out.push_str(&format!("{line}\n"));
                    }
                }
            }
            Err(e) => {
                err.push_str(&format!("slice: {file_str}: {e}\n"));
                code = 1;
            }
        }
    }
    (code, out, err)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    /// Test fixtures: Windows keeps the original strings; unix uses `/bin/sh` equivalents.
    const PATH_SEP: char = if cfg!(windows) { ';' } else { ':' };

    /// Writes an executable shim `name` (Windows: `name.cmd` with `win_body`; unix: `name` with `#!/bin/sh` + `unix_body`, mode 0o755).
    fn write_shim(dir: &Path, name: &str, win_body: &str, unix_body: &str) -> PathBuf {
        if cfg!(windows) {
            let p = dir.join(format!("{name}.cmd"));
            fs::write(&p, win_body).unwrap();
            p
        } else {
            let p = dir.join(name);
            fs::write(&p, format!("#!/bin/sh\n{unix_body}")).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
            }
            p
        }
    }

    #[test]
    fn jq_precedence_unary_recursion_and_values() {
        let doc: Value = serde_json::json!({"a": 5, "arr": [1, null, "x"]}).into();

        let no_abort = AtomicBool::new(false);
        let mul_mod = parse_jq_expr("10 * 2 % 6").unwrap();
        assert_eq!(eval_jq(&mul_mod, &doc, &no_abort).unwrap(), vec![serde_json::json!(2)]);

        let sub_add = parse_jq_expr("10 - 3 + 2").unwrap();
        assert_eq!(eval_jq(&sub_add, &doc, &no_abort).unwrap(), vec![serde_json::json!(9)]);

        let neg_field = parse_jq_expr("-.a").unwrap();
        assert_eq!(eval_jq(&neg_field, &doc, &no_abort).unwrap(), vec![serde_json::json!(-5)]);

        let sci = parse_jq_expr("1e-5").unwrap();
        let sci_res = eval_jq(&sci, &doc, &no_abort).unwrap();
        assert!((sci_res[0].as_f64().unwrap() - 1e-5).abs() < 1e-12);

        let vals = parse_jq_expr(".arr[] | values").unwrap();
        assert_eq!(
            eval_jq(&vals, &doc, &no_abort).unwrap(),
            vec![serde_json::json!(1), serde_json::json!("x")]
        );

        let deep = format!("{}.{}", "(".repeat(200), ")".repeat(200));
        assert!(parse_jq_expr(&deep).is_err());

        // UTF-8 BOM + jq filter
        let bom_raw = "\u{FEFF}{\"k\":\"ok\"}";
        let clean_raw = bom_raw.strip_prefix('\u{FEFF}').unwrap_or(bom_raw);
        let parsed_doc: Value = serde_json::from_str(clean_raw).unwrap();
        let k_expr = parse_jq_expr(".k").unwrap();
        assert_eq!(
            eval_jq(&k_expr, &parsed_doc, &no_abort).unwrap(),
            vec![serde_json::json!("ok")]
        );
    }

    #[cfg_attr(not(windows), allow(dead_code))]
    fn test_ctx() -> ExecCtx {
        ExecCtx {
            stats: Arc::new(crate::shell::ExecStats::default()),
            root: None,
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        }
    }

    /// Runs the built-in jq directly (no host-`jq` fallback) with an empty stdin.
    #[cfg_attr(not(windows), allow(dead_code))]
    fn run_jq_direct(args: &[&str], cwd: &Path) -> (i32, String, String) {
        let ctx = test_ctx();
        let (stdin_r, stdin_w) = deno_task_shell::pipe();
        drop(stdin_w);
        let (out_r, mut out_w) = deno_task_shell::pipe();
        let (err_r, mut err_w) = deno_task_shell::pipe();
        let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
        let code = run_jq_sync(&args, cwd, &ctx, stdin_r, &mut out_w, &mut err_w);
        drop(out_w);
        drop(err_w);
        let mut out = Vec::new();
        let mut err = Vec::new();
        out_r.pipe_to(&mut out).unwrap();
        err_r.pipe_to(&mut err).unwrap();
        (
            code,
            String::from_utf8_lossy(&out).replace("\r\n", "\n"),
            String::from_utf8_lossy(&err).into_owned(),
        )
    }

    #[test]
    fn jq_string_interpolation_renders_parts_and_dynamic_keys() {
        let no_abort = AtomicBool::new(false);
        let ev = |filter: &str, doc: &Value| {
            eval_jq(&parse_jq_expr(filter).unwrap(), doc, &no_abort).unwrap()
        };
        let doc: Value = serde_json::json!({
            "a": 5, "b": "x", "id": 7, "v": "ok", "x": {"y": 9},
            "obj": {"k_7": 1}, "k_7": "dyn", "arr": [1, 2], "n": null, "o": {"q": true}
        })
        .into();

        // Every JSON type renders like `tostring` (strings unquoted, the rest as JSON).
        assert_eq!(ev(r#""v=\(.a)""#, &doc), vec![serde_json::json!("v=5")]);
        assert_eq!(
            ev(r#""\(.a):\(.b)|\(.arr)|\(.n)|\(.o)""#, &doc),
            vec![serde_json::json!("5:x|[1,2]|null|{\"q\":true}")]
        );
        // Escapes decode around interpolations; `\\(` is a literal backslash + paren.
        assert_eq!(
            ev(r#""l\n\(.a)\t\"q\"\\""#, &doc),
            vec![serde_json::json!("l\n5\t\"q\"\\")]
        );
        assert_eq!(ev(r#""\\(.a)""#, &doc), vec![serde_json::json!(r"\(.a)")]);
        // Nested parens, a ')' inside an inner string, a comment, nested interpolation.
        assert_eq!(ev(r#""\((.a + 1) * 2)""#, &doc), vec![serde_json::json!("12")]);
        assert_eq!(ev(r#""\(.a | "x)y")""#, &doc), vec![serde_json::json!("x)y")]);
        assert_eq!(ev("\"\\(.a # )\n)\"", &doc), vec![serde_json::json!("5")]);
        assert_eq!(
            ev(r#""o=\(.x | "i=\(.y)")""#, &doc),
            vec![serde_json::json!("o=i=9")]
        );
        // Multiple outputs form a cartesian product; `empty` yields nothing.
        let mut prod: Vec<String> = ev(r#""\(1,2)-\(3,4)""#, &Value::Null)
            .into_iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect();
        prod.sort();
        assert_eq!(prod, ["1-3", "1-4", "2-3", "2-4"]);
        assert!(ev(r#""\(empty)""#, &doc).is_empty());
        // Dynamic object keys and dynamic field access (also as a postfix stage).
        assert_eq!(ev(r#"{"k_\(.id)": .v}"#, &doc), vec![serde_json::json!({"k_7": "ok"})]);
        assert_eq!(ev(r#"."k_\(.id)""#, &doc), vec![serde_json::json!("dyn")]);
        assert_eq!(ev(r#".obj."k_\(.id)""#, &doc), vec![serde_json::json!(1)]);
        assert_eq!(ev(r#".obj."nope_\(.id)"?"#, &doc), vec![serde_json::json!(null)]);

        // `$vars` resolve inside interpolations (validated and evaluated).
        let mut vars: HashMap<String, Value> = HashMap::new();
        vars.insert("x".to_string(), Value::String("hi".to_string()));
        let ast = parse_jq_expr(r#""\($x)\t\(.id)""#).unwrap();
        validate_jq_vars(&ast, &vars).unwrap();
        assert_eq!(
            eval_jq_with_vars(&ast, &doc, &vars, &no_abort).unwrap(),
            vec![serde_json::json!("hi\t7")]
        );
        let undefined = parse_jq_expr(r#""\($nope)""#).unwrap();
        assert!(matches!(
            validate_jq_vars(&undefined, &vars).as_ref().map_err(|e| e.kind()),
            Err(JqParseErrorKind::Syntax(m)) if m.contains("$nope is not defined")
        ));
    }

    #[test]
    fn jq_parse_errors_split_unsupported_features_from_syntax_typos() {
        let reason = |args: &[&str]| {
            jq_unsupported_filter_reason(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>())
        };
        let mut base_vars: HashMap<String, Value> = HashMap::new();
        base_vars.insert("ARGS".to_string(), Value::Null);
        let compile = |f: &str| {
            parse_jq_expr(f).and_then(|ast| validate_jq_vars(&ast, &base_vars).map(|()| ast))
        };

        // Real jq features outside the subset: `Unsupported`, fallback-eligible.
        for f in [
            ". as $v | $v",
            "reduce .[] as $x (0; . + $x)",
            "foreach .[] as $x (0; .)",
            "try .a catch .b",
            "def f: .; f",
            "label $out | 1",
            ".[] | @csv",
            "@base64",
            ".a |= 1",
            ".a += 1",
            ".a -= 1",
            ".a *= 2",
            ".a /= 2",
            ".a %= 2",
            ".a //= 3",
            ".a = 1",
            "..",
            ".. | numbers",
            "keys?",
            "(.a | tonumber)?",
            "$ENV.PATH",
            "$__loc__",
            "env",
            r#"sub("a"; "b")"#,
            r#"test("a"; "i")"#,
            "unique_by(.a)",
            "lenght",
            r#""\(.a | @csv)""#,
            r#""\(. as $x | $x)""#,
        ] {
            let r = reason(&[f]);
            assert!(
                r.as_deref().is_some_and(|s| s.starts_with("unsupported jq filter (")),
                "filter `{f}` -> {r:?}"
            );
            match compile(f) {
                Err(e) if matches!(e.kind(), JqParseErrorKind::Unsupported(_)) => assert!(
                    e.to_string().starts_with("jq: unsupported in built-in jq: "),
                    "{e}"
                ),
                other => panic!("filter `{f}`: expected Unsupported, got {other:?}"),
            }
        }

        // Genuine typos stay fail-closed `Syntax` errors and never fall back.
        for f in [
            ".a +",
            ".[",
            "[1, 2",
            "{a: 1",
            "\"unterminated",
            "select()",
            ".a ]",
            "1 +* 2",
            "!true",
            "if . then 1",
            ". then",
            "$",
            r#""\(.a""#,
            r#""\()""#,
            r#""\(.a +)""#,
        ] {
            assert_eq!(reason(&[f]), None, "filter `{f}` must not fall back");
            assert!(
                matches!(
                    compile(f).as_ref().map_err(|e| e.kind()),
                    Err(JqParseErrorKind::Syntax(_))
                ),
                "filter `{f}`"
            );
        }

        // Depth limits (here: nested interpolations) are `Syntax`, never fallback.
        let mut nested = ".a".to_string();
        for _ in 0..80 {
            nested = format!("\"\\({nested})\"");
        }
        assert_eq!(reason(&[nested.as_str()]), None);
        assert!(matches!(
            parse_jq_expr(&nested).as_ref().map_err(|e| e.kind()),
            Err(JqParseErrorKind::Syntax(m)) if m.contains("maximum depth")
        ));

        // Supported filters, field lookalikes of keywords, and `--arg`-bound `$ENV`.
        let supported: &[&[&str]] = &[
            &[".a == 1"],
            &[".try"],
            &[".a.reduce"],
            &["{reduce: 1}"],
            &["{try}"],
            &[".a | tostring | ltrimstr(\"x\")"],
            &[r#""\(.a)""#],
            &[".a? // 1"],
            &[".[]?"],
            &["--help"],
            &["--arg", "ENV", "x", "$ENV"],
        ];
        for args in supported {
            assert_eq!(reason(args), None, "args {args:?}");
        }
    }

    #[test]
    fn jq_tojson_fromjson_and_trimstr_builtins() {
        let no_abort = AtomicBool::new(false);
        let ev = |filter: &str, doc: &Value| {
            eval_jq(&parse_jq_expr(filter).unwrap(), doc, &no_abort)
        };
        let doc: Value =
            serde_json::json!({"s": "foobar", "j": "{\"a\":[1,2]}", "n": 3, "bad": "{x"}).into();
        assert_eq!(ev(".n | tojson", &doc).unwrap(), vec![serde_json::json!("3")]);
        assert_eq!(ev(".s | tojson", &doc).unwrap(), vec![serde_json::json!("\"foobar\"")]);
        assert_eq!(
            ev(r#"{a: [1, "x"]} | tojson"#, &doc).unwrap(),
            vec![serde_json::json!("{\"a\":[1,\"x\"]}")]
        );
        assert_eq!(ev(".j | fromjson | .a[1]", &doc).unwrap(), vec![serde_json::json!(2)]);
        assert_eq!(
            ev(r#"[1, "x", null] | tojson | fromjson"#, &doc).unwrap(),
            vec![serde_json::json!([1, "x", null])]
        );
        assert!(ev(".bad | fromjson", &doc).is_err());
        assert!(ev(".n | fromjson", &doc).is_err());
        assert_eq!(
            ev(
                r#".s | ltrimstr("foo"), rtrimstr("bar"), ltrimstr("bar"), rtrimstr("foo"), ltrimstr(1)"#,
                &doc
            )
            .unwrap(),
            vec![
                serde_json::json!("bar"),
                serde_json::json!("foo"),
                serde_json::json!("foobar"),
                serde_json::json!("foobar"),
                serde_json::json!("foobar"),
            ]
        );
        assert_eq!(ev(r#".n | ltrimstr("3")"#, &doc).unwrap(), vec![serde_json::json!(3)]);
        assert!(parse_jq_expr("ltrimstr").is_err(), "ltrimstr requires an argument");
    }

    #[cfg(windows)]
    #[test]
    fn jq_cli_interpolates_vars_reads_dev_null_and_labels_unsupported() {
        let dir = std::env::temp_dir().join(format!("fastsh_jq_interp_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("rows.json"), "{\"id\":7}\n{\"id\":8}\n").unwrap();

        let (code, out, err) =
            run_jq_direct(&["-r", "--arg", "x", "hi", r#""\($x)\t\(.id)""#, "rows.json"], &dir);
        assert_eq!(code, 0, "err={err}");
        assert_eq!(out, "hi\t7\nhi\t8\n");

        let (code, out, err) =
            run_jq_direct(&["-c", "--arg", "k", "name", r#"{"\($k)_\(.id)": .id}"#, "rows.json"], &dir);
        assert_eq!(code, 0, "err={err}");
        assert_eq!(out, "{\"name_7\":7}\n{\"name_8\":8}\n");

        // `/dev/null` and `NUL` are empty input files, never path lookups.
        for null_dev in ["/dev/null", "NUL"] {
            let (code, out, err) = run_jq_direct(&[".", null_dev], &dir);
            assert_eq!((code, out.as_str(), err.as_str()), (0, "", ""), "{null_dev}");
            let (code, out, err) = run_jq_direct(&["-c", "-s", ".", null_dev], &dir);
            assert_eq!((code, out.as_str()), (0, "[]\n"), "{null_dev} err={err}");
        }
        let (code, out, err) = run_jq_direct(&["-r", ".id", "rows.json", "/dev/null"], &dir);
        assert_eq!((code, out.as_str()), (0, "7\n8\n"), "err={err}");

        // Unsupported features exit 3 with the prefix the host-`jq` fallback keys on;
        // typos exit 3 with a plain syntax error.
        let (code, _, err) = run_jq_direct(&["-n", "[1,2] | @csv"], &dir);
        assert_eq!(code, 3);
        assert!(err.starts_with("jq: unsupported in built-in jq:"), "err={err}");
        let (code, _, err) = run_jq_direct(&["-n", "$ENV.PATH"], &dir);
        assert_eq!(code, 3);
        assert!(err.starts_with("jq: unsupported in built-in jq:"), "err={err}");
        let (code, _, err) = run_jq_direct(&["-n", "1 +"], &dir);
        assert_eq!(code, 3);
        assert!(!err.contains("unsupported in built-in jq"), "err={err}");

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(windows)]
    #[test]
    fn outline_and_slice_treat_dev_null_as_empty_and_markdown_uses_shared_fences() {
        let dir = std::env::temp_dir().join(format!("fastsh_outline_devnull_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("doc.md"),
            "# Intro\n```code``` inline span\n\t# tab indented not heading\n## Section Two\n```\n# in fence\n```\n### After\n",
        )
        .unwrap();
        let ctx = test_ctx();

        let (code, out, err) = run_outline_sync(&["doc.md".into()], &dir, &ctx);
        assert_eq!(code, 0, "err={err}");
        assert!(out.contains("doc.md:1: # Intro"), "out={out}");
        assert!(out.contains("doc.md:4: ## Section Two"), "out={out}");
        assert!(out.contains("doc.md:8: ### After"), "out={out}");
        assert!(!out.contains("tab indented"), "out={out}");
        assert!(!out.contains("in fence"), "out={out}");
        assert!(is_markdown_heading("   # three spaces"));
        assert!(!is_markdown_heading("\t# tab"));
        assert!(!is_markdown_heading("    # four spaces"));

        for null_dev in ["/dev/null", "NUL"] {
            let (code, out, err) = run_outline_sync(&[null_dev.into()], &dir, &ctx);
            assert_eq!((code, out.as_str(), err.as_str()), (0, "", ""), "outline {null_dev}");
            let (code, out, err) = run_slice_sync(&[format!("{null_dev}:1-5")], &dir, &ctx);
            assert_eq!(code, 0, "slice {null_dev} err={err}");
            assert!(out.contains("(of 0, past EOF)"), "slice {null_dev} out={out}");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn outline_max_lines_zero_and_slice_past_eof() {
        let base = std::env::temp_dir().join(format!("fastsh_code_tests_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let rs = base.join("m.rs");
        fs::write(
            &rs,
            "pub fn f1() {}\npub fn f2() {}\npub fn f3() {}\npub fn f4() {}\n",
        )
        .unwrap();

        let ctx = ExecCtx {
            stats: Arc::new(crate::shell::ExecStats::default()),
            root: None,
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        let (c, out, err) = run_outline_sync(
            &["--max-lines".into(), "0".into(), "m.rs".into()],
            &base,
            &ctx,
        );
        assert_eq!(c, 0, "err: {err}");
        assert!(out.contains("f1"));
        assert!(out.contains("f4"));
        assert!(!out.contains("truncated at"));

        let (sc, sout, serr) = run_slice_sync(&["m.rs:10-20".into()], &base, &ctx);
        assert_eq!(sc, 0, "err: {serr}");
        assert!(sout.contains("past EOF"));

        // jq i64::MIN % -1 must not panic
        let mod_expr = parse_jq_expr("-9223372036854775808 % -1").unwrap();
        assert_eq!(eval_jq(&mod_expr, &Value::Null, &AtomicBool::new(false)).unwrap(), vec![serde_json::json!(0)]);

        // outline includes Rust pub(crate), pub(super), unsafe fn, const fn, but still excludes pub use
        assert!(is_outline_line("rs", "pub(crate) fn helper() {}"));
        assert!(is_outline_line("rs", "pub(super) struct Inner;"));
        assert!(is_outline_line("rs", "unsafe fn danger() {}"));
        assert!(is_outline_line("rs", "const fn cval() -> usize { 1 }"));
        assert!(!is_outline_line("rs", "pub(crate) use foo::bar;"));

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn outline_match_filters_declarations_before_the_line_limit() {
        let base = std::env::temp_dir().join(format!("fastsh_outline_match_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let file = "path_only.rs";
        let mut source: String = (0..200).map(|i| format!("fn filler_{i}() {{}}\n")).collect();
        source.push_str("pub fn pick_one() {\n    body_only();\n}\npub fn pick_two() {}\n");
        fs::write(base.join(file), source).unwrap();
        let ctx = ExecCtx {
            stats: Arc::new(crate::shell::ExecStats::default()),
            root: None,
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        let run = |args: &[&str]| {
            let args: Vec<_> = args.iter().map(|&s| s.to_owned()).collect();
            run_outline_sync(&args, &base, &ctx)
        };

        let (code, out, err) = run(&[file]);
        assert_eq!(code, 0, "{err}");
        assert!(out.contains("filler_199") && out.contains("truncated at 200"));
        assert!(!out.contains("pick_one"));

        let pattern = r"^pub fn pick_(one|two)\(\)";
        let (code, out, err) = run(&["--match", pattern, "-n", "1", file]);
        assert_eq!(code, 0, "{err}");
        assert_eq!(out.lines().next(), Some("path_only.rs:201: pub fn pick_one()"));
        assert!(out.contains("truncated at 1") && !out.contains("pick_two"));

        let (code, out, err) = run(&["-n", "0", "--match", pattern, file]);
        assert_eq!(code, 0, "{err}");
        assert_eq!(
            out,
            "path_only.rs:201: pub fn pick_one()\npath_only.rs:204: pub fn pick_two() {}\n"
        );
        assert_eq!(
            run(&["--match", "path_only|body_only", file]),
            (0, String::new(), String::new())
        );

        let (code, out, err) = run(&["--match", "[", "missing.rs"]);
        assert_eq!(code, 1);
        assert!(
            out.is_empty() && err.contains("regex") && !err.contains("missing.rs"),
            "{err}"
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn outline_strips_utf8_bom_on_line_one_and_jq_respects_abort() {
        let base = std::env::temp_dir().join(format!("fastsh_code_bom_abort_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let rs = base.join("bom.rs");
        fs::write(&rs, "\u{FEFF}pub fn bom_first_line() {}\npub fn second_line() {}\n").unwrap();

        let ctx = ExecCtx {
            stats: Arc::new(crate::shell::ExecStats::default()),
            root: None,
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        let (c, out, err) = run_outline_sync(&["bom.rs".into()], &base, &ctx);
        assert_eq!(c, 0, "err: {err}");
        assert!(out.contains("bom.rs:1: pub fn bom_first_line()"), "out: {out}");
        assert!(out.contains("bom.rs:2: pub fn second_line()"), "out: {out}");
        assert!(!out.contains('\u{FEFF}'));

        let expr = parse_jq_expr(".[]").unwrap();
        let doc: Value = serde_json::json!([1, 2, 3]).into();
        let aborted = AtomicBool::new(true);
        assert!(eval_jq(&expr, &doc, &aborted).is_err());

        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn jq_pratt_64bit_streams_and_flag_edge_cases() {
        let no_abort = AtomicBool::new(false);

        // 1. Exact 64-bit integer equality & arithmetic (9007199254740992 != 9007199254740993)
        let neq = parse_jq_expr("9007199254740992 != 9007199254740993").unwrap();
        assert_eq!(eval_jq(&neq, &Value::Null, &no_abort).unwrap(), vec![serde_json::json!(true)]);

        let eq = parse_jq_expr("9007199254740992 == 9007199254740993").unwrap();
        assert_eq!(eval_jq(&eq, &Value::Null, &no_abort).unwrap(), vec![serde_json::json!(false)]);

        let add64 = parse_jq_expr("9007199254740992 + 1 == 9007199254740993").unwrap();
        assert_eq!(eval_jq(&add64, &Value::Null, &no_abort).unwrap(), vec![serde_json::json!(true)]);

        // 2. [1,2,3] | add -> 6 (exact integer, not 6.0)
        let add_expr = parse_jq_expr("[1,2,3] | add").unwrap();
        let add_res = eval_jq(&add_expr, &Value::Null, &no_abort).unwrap();
        assert_eq!(add_res, vec![serde_json::json!(6)]);
        assert_eq!(serde_json::to_string(&add_res[0]).unwrap(), "6");

        // 3. Array subtraction `. - [2]`
        let arr_sub = parse_jq_expr(". - [2]").unwrap();
        let arr_in: Value = serde_json::json!([1, 2, 3, 2]).into();
        assert_eq!(
            eval_jq(&arr_sub, &arr_in, &no_abort).unwrap(),
            vec![serde_json::json!([1, 3])]
        );

        // 4. Multi-value stream BinOp and ObjCtor
        let stream_binop = parse_jq_expr("(1, 2) + (10, 20)").unwrap();
        assert_eq!(
            eval_jq(&stream_binop, &Value::Null, &no_abort).unwrap(),
            vec![
                serde_json::json!(11),
                serde_json::json!(21),
                serde_json::json!(12),
                serde_json::json!(22),
            ]
        );

        let stream_obj = parse_jq_expr("{a: (1, 2), b: (3, 4)}").unwrap();
        assert_eq!(
            eval_jq(&stream_obj, &Value::Null, &no_abort).unwrap(),
            vec![
                serde_json::json!({"a": 1, "b": 3}),
                serde_json::json!({"a": 1, "b": 4}),
                serde_json::json!({"a": 2, "b": 3}),
                serde_json::json!({"a": 2, "b": 4}),
            ]
        );

        // 5. Fail-closed jq syntax errors (exit 3)
        for bad in ["", "1 +", "((1)", "unknown_func", "\"unterminated", "select()"] {
            assert!(parse_jq_expr(bad).is_err(), "expected error for `{bad}`");
        }
        let bad_cli = crate::shell::run_command("printf '{}' | jq '1 +'", None, None)
            .await
            .unwrap();
        assert_eq!(bad_cli.exit_code, 3);

        // 6. jq -rcs short cluster, slice -C5 / --context=5, outline --max-lines invalid numbers
        let jq_rcs = crate::shell::run_command(
            "printf '{\"x\":\"a\"}\\n{\"x\":\"b\"}\\n' | jq -rcs '.[1].x'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(jq_rcs.exit_code, 0, "stderr: {}", jq_rcs.stderr);
        assert_eq!(jq_rcs.stdout.trim(), "b");

        let base = std::env::temp_dir().join(format!("fastsh_code_t2_flags_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let file = base.join("sample.rs");
        fs::write(&file, "fn f1() {}\nfn f2() {}\nfn f3() {}\nfn f4() {}\nfn f5() {}\n").unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        let slice_c5 = crate::shell::run_command("slice -C1 sample.rs:3", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(slice_c5.exit_code, 0, "stderr: {}", slice_c5.stderr);
        assert!(slice_c5.stdout.contains("2: fn f2()"));
        assert!(slice_c5.stdout.contains("4: fn f4()"));
        assert!(!slice_c5.stdout.contains("5: fn f5()"));

        let slice_eq = crate::shell::run_command("slice --context=1 sample.rs:3", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(slice_eq.exit_code, 0, "stderr: {}", slice_eq.stderr);
        assert!(slice_eq.stdout.contains("2: fn f2()"));

        for bad_flag_cmd in [
            "slice -C -1 sample.rs:1",
            "slice --context=abc sample.rs:1",
            "outline --max-lines=-1 sample.rs",
            "outline --max-lines abc sample.rs",
        ] {
            let r = crate::shell::run_command(bad_flag_cmd, Some(&cwd_str), None)
                .await
                .unwrap();
            assert_ne!(r.exit_code, 0, "expected error for `{bad_flag_cmd}`");
        }

        crate::workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn outline_uses_workspace_walk_gitignore_hint_and_root_fence() {
        let base = std::env::temp_dir().join(format!("fastsh_outline_walk_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let repo = base.join("repo");
        let outside = base.join("outside");
        fs::create_dir_all(repo.join("src").join("ignored_sub")).unwrap();
        fs::create_dir_all(repo.join("ignored_dir")).unwrap();
        fs::create_dir_all(repo.join(".hidden_dir")).unwrap();
        fs::create_dir_all(&outside).unwrap();

        fs::write(repo.join(".gitignore"), "ignored_dir/\nignored_sub/\n").unwrap();
        fs::write(repo.join("src").join("lib.rs"), "pub fn visible_api() {}\n").unwrap();
        fs::write(
            repo.join("src").join("ignored_sub").join("skip.rs"),
            "pub fn ignored_sub_api() {}\n",
        )
        .unwrap();
        fs::write(
            repo.join("ignored_dir").join("skip.rs"),
            "pub fn ignored_dir_api() {}\n",
        )
        .unwrap();
        fs::write(
            repo.join(".hidden_dir").join("secret.rs"),
            "pub fn hidden_api() {}\n",
        )
        .unwrap();
        fs::write(outside.join("secret.rs"), "pub fn outside_secret() {}\n").unwrap();

        #[cfg(windows)]
        let _ = std::os::windows::fs::symlink_file(
            outside.join("secret.rs"),
            repo.join("src").join("escape.rs"),
        );

        let repo_str = repo.to_string_lossy().into_owned();
        let cold = crate::shell::run_command_with_root("outline .", Some(&repo_str), None, Some(&repo))
            .await
            .unwrap();
        assert_eq!(cold.exit_code, 0, "stderr: {}", cold.stderr);
        assert!(cold.stdout.contains("visible_api"), "cold: {}", cold.stdout);
        assert!(!cold.stdout.contains("ignored_dir_api"), "cold: {}", cold.stdout);
        assert!(!cold.stdout.contains("ignored_sub_api"), "cold: {}", cold.stdout);
        assert!(!cold.stdout.contains("hidden_api"), "cold: {}", cold.stdout);
        assert!(!cold.stdout.contains("outside_secret"), "cold: {}", cold.stdout);
        assert!(
            cold.hint.as_deref().unwrap_or("").contains("hidden/ignored skipped"),
            "hint: {:?}",
            cold.hint
        );

        let warm = crate::shell::run_command_with_root("outline .", Some(&repo_str), None, Some(&repo))
            .await
            .unwrap();
        assert_eq!(warm.exit_code, 0, "stderr: {}", warm.stderr);
        assert_eq!(warm.stdout, cold.stdout);
        assert!(
            warm.hint.as_deref().unwrap_or("").contains("hidden/ignored skipped"),
            "warm hint: {:?}",
            warm.hint
        );

        // Ancestor `.gitignore` discovery when walking subdirectory `src/`
        let sub_str = repo.join("src").to_string_lossy().into_owned();
        let sub = crate::shell::run_command("outline .", Some(&sub_str), None)
            .await
            .unwrap();
        assert_eq!(sub.exit_code, 0, "stderr: {}", sub.stderr);
        assert!(sub.stdout.contains("visible_api"), "sub: {}", sub.stdout);
        assert!(!sub.stdout.contains("ignored_sub_api"), "sub: {}", sub.stdout);

        crate::workspace_cache::global().unwatch_root(&repo);
        crate::workspace_cache::global().unwatch_root(&repo.join("src"));
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn jq_null_input_alternative_operator_and_code_help_flags() {
        let no_abort = AtomicBool::new(false);

        // 1. jq alternative operator `//` semantics, precedence, and short-circuiting
        let doc: Value = serde_json::json!({
            "hooks": null,
            "flag": false,
            "zero": 0,
            "empty_str": "",
            "nested": {"b": "val"}
        })
        .into();
        for (expr, expected) in [
            (r#".hooks // "none""#, vec![serde_json::json!("none")]),
            (r#".flag // "none""#, vec![serde_json::json!("none")]),
            (r#".zero // "none""#, vec![serde_json::json!(0)]),
            (r#".empty_str // "none""#, vec![serde_json::json!("")]),
            (r#".hooks // .flag // .nested.b // "fb""#, vec![serde_json::json!("val")]),
            (r#"empty // "fallback""#, vec![serde_json::json!("fallback")]),
            (r#"(null, 1, false, 2) // 9"#, vec![serde_json::json!(1), serde_json::json!(2)]),
            (r#"(null, false) // 9"#, vec![serde_json::json!(9)]),
            (r#"1 // (1 / 0)"#, vec![serde_json::json!(1)]),
            (r#"{h: (.hooks // "none"), z: .zero // 99}"#, vec![serde_json::json!({"h": "none", "z": 0})]),
            (r#"1, null // 2"#, vec![serde_json::json!(1), serde_json::json!(2)]),
        ] {
            let ast = parse_jq_expr(expr).unwrap();
            assert_eq!(eval_jq(&ast, &doc, &no_abort).unwrap(), expected, "expr: {expr}");
        }

        // 2. jq -n / --null-input via CLI without stdin
        let jq_n = crate::shell::run_command(r#"jq -n '{"a": 1, "b": (null // "fb")}'"#, None, None)
            .await
            .unwrap();
        assert_eq!(jq_n.exit_code, 0, "stderr: {}", jq_n.stderr);
        let parsed_val: Value = serde_json::from_str(&jq_n.stdout).unwrap();
        assert_eq!(parsed_val, serde_json::json!({"a": 1, "b": "fb"}));

        let jq_long_n = crate::shell::run_command(r#"jq --null-input -c '{x: (2 + 3)}'"#, None, None)
            .await
            .unwrap();
        assert_eq!(jq_long_n.exit_code, 0, "stderr: {}", jq_long_n.stderr);
        assert_eq!(jq_long_n.stdout.trim(), r#"{"x":5}"#);

        // 3. --help / -h exits 0 cleanly for jq, outline, slice
        for cmd in [
            "jq --help",
            "jq -h",
            "outline --help",
            "outline -h",
            "slice --help",
            "slice -h",
        ] {
            let r = crate::shell::run_command(cmd, None, None).await.unwrap();
            assert_eq!(r.exit_code, 0, "cmd={cmd} stderr={}", r.stderr);
            assert!(r.stdout.starts_with("usage: "), "cmd={cmd} out={}", r.stdout);
            assert!(r.stderr.is_empty(), "cmd={cmd} stderr={}", r.stderr);
        }
    }

    #[tokio::test]
    async fn jq_deep_chains_reject_cleanly_and_drop_iteratively() {
        // 1. Moderate valid chain succeeds
        let ok_sum = vec!["1"; 33].join("+");
        let r_ok = crate::shell::run_command(&format!("jq -n '{ok_sum}'"), None, None)
            .await
            .unwrap();
        assert_eq!(r_ok.exit_code, 0, "stderr={}", r_ok.stderr);
        assert_eq!(r_ok.stdout.trim(), "33");

        // 2. Reported 13,000 `+` chain + sibling postfix/elif/cross-precedence chains fail cleanly
        let plus_13k = vec!["1"; 13_001].join("+");
        assert!(parse_jq_expr(&plus_13k).is_err());
        let r_plus = crate::shell::run_command(&format!("jq -n '{plus_13k}'"), None, None)
            .await
            .unwrap();
        assert_eq!(r_plus.exit_code, 3, "stderr={}", r_plus.stderr);
        assert!(r_plus.stderr.contains("maximum depth"), "stderr={}", r_plus.stderr);

        let dot_13k = ".a".repeat(13_000);
        assert!(parse_jq_expr(&dot_13k).is_err());

        let idx_13k = format!(".{}", "[0]".repeat(13_000));
        assert!(parse_jq_expr(&idx_13k).is_err());

        let elif_5k = format!(
            "if false then 1 {}else 2 end",
            "elif false then 1 ".repeat(5_000)
        );
        assert!(parse_jq_expr(&elif_5k).is_err());

        // Cross-precedence stacking (40 `*` + 40 `+` = height > MAX_JQ_DEPTH) must not bypass height limit
        let cross_prec = format!(
            "{}+{}",
            vec!["1"; 41].join("*"),
            vec!["1"; 40].join("+")
        );
        assert!(parse_jq_expr(&cross_prec).is_err());

        // 3. Tight-stack guard (512 KiB in debug -> guarantees wide ARM64 2 MiB headroom)
        std::thread::Builder::new()
            .name("jq_tight_stack".into())
            .stack_size(512 * 1024)
            .spawn(|| {
                let parens = format!("{}.{}", "(".repeat(200), ")".repeat(200));
                assert!(parse_jq_expr(&parens).is_err());
                let bracks = format!("{}.{}", "[".repeat(200), "]".repeat(200));
                assert!(parse_jq_expr(&bracks).is_err());
                let negs = format!("{}1", "-".repeat(200));
                assert!(parse_jq_expr(&negs).is_err());
                let objs = format!("{}1{}", "{a:".repeat(200), "}".repeat(200));
                assert!(parse_jq_expr(&objs).is_err());
                let ifs = format!("{}1{}", "if true then ".repeat(200), " end".repeat(200));
                assert!(parse_jq_expr(&ifs).is_err());
            })
            .unwrap()
            .join()
            .unwrap();

        // 4. Synthetic 50,000-deep JqExpr drops iteratively without overflowing the stack
        let mut deep = JqExpr::Literal(Value::Number(Number::from(1)));
        for _ in 0..50_000 {
            deep = JqExpr::BinOp(
                "+".to_string(),
                Box::new(deep),
                Box::new(JqExpr::Literal(Value::Number(Number::from(1)))),
            );
        }
        drop(deep);
    }

    #[tokio::test]
    async fn wave2_jq_order_group_flatten_and_outline_cs_java_kt_md_hints() {
        let dir = std::env::temp_dir().join(format!("fastsh_wave2_code_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cwd_s = dir.to_string_lossy().to_string();

        // 1. jq key insertion order, keys vs keys_unsorted, -S recursive sort, and >16-key map
        let r_ord = crate::shell::run_command(
            r#"printf '{"z":1,"a":2,"m":3}' | jq -c '.'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_ord.exit_code, 0, "stderr={}", r_ord.stderr);
        assert_eq!(r_ord.stdout.trim(), r#"{"z":1,"a":2,"m":3}"#);

        let r_unsorted = crate::shell::run_command(
            r#"printf '{"z":1,"a":2,"m":3}' | jq -c 'keys_unsorted'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_unsorted.stdout.trim(), r#"["z","a","m"]"#);

        let r_sort = crate::shell::run_command(
            r#"printf '{"z":{"b":1,"a":2},"a":3}' | jq -S -c '.'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_sort.stdout.trim(), r#"{"a":3,"z":{"a":2,"b":1}}"#);

        // Large (>16 key) object exercises lazy HashMap index while keeping insertion order
        let pairs: Vec<String> = (0..25).rev().map(|i| format!(r#""k{i:02}":{i}"#)).collect();
        let big_json = format!("{{{}}}", pairs.join(","));
        fs::write(dir.join("big.json"), &big_json).unwrap();
        let r_big = crate::shell::run_command(
            "jq -c 'keys_unsorted[0], .k00, .k24' big.json",
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_big.exit_code, 0, "stderr={}", r_big.stderr);
        assert_eq!(r_big.stdout.replace("\r\n", "\n"), "\"k24\"\n0\n24\n");

        // 2. jq structural group_by (1 vs "1", stable order, object key order equivalence)
        let r_grp = crate::shell::run_command(
            r#"printf '[{"k":"1","v":1},{"k":1,"v":2},{"k":"1","v":3}]' | jq -c 'group_by(.k)'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_grp.exit_code, 0, "stderr={}", r_grp.stderr);
        assert_eq!(
            r_grp.stdout.trim(),
            r#"[[{"k":1,"v":2}],[{"k":"1","v":1},{"k":"1","v":3}]]"#
        );

        // 3. jq recursive flatten and flatten(depth) + negative depth error
        let r_flat = crate::shell::run_command(
            r#"printf '[1,[2,[3,[4]]]]' | jq -c 'flatten, flatten(1), flatten(2)'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_flat.exit_code, 0, "stderr={}", r_flat.stderr);
        assert_eq!(
            r_flat.stdout.replace("\r\n", "\n"),
            "[1,2,3,4]\n[1,2,[3,[4]]]\n[1,2,3,[4]]\n"
        );

        let r_flat_neg = crate::shell::run_command(
            r#"printf '[1,[2]]' | jq -c 'flatten(-1)'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_ne!(r_flat_neg.exit_code, 0);

        // 4. outline C#, Java, Kotlin, Markdown (explicit + fence skip), and unsupported-ext hint
        fs::write(
            dir.join("Sample.cs"),
            "namespace App.Core;\n[Serializable] public sealed class Engine {\n    public record struct Point(int X, int Y);\n    public delegate Task<int> Handler(string s);\n}\n",
        )
        .unwrap();
        fs::write(
            dir.join("App.java"),
            "package com.example;\n@SuppressWarnings(\"all\") public record User(String name) {}\n",
        )
        .unwrap();
        fs::write(
            dir.join("Main.kt"),
            "package demo\ndata class Item(val id: Int)\nsuspend fun <T> load(x: T) {}\n",
        )
        .unwrap();
        fs::write(
            dir.join("GUIDE.md"),
            "# Title\n```sh\n# not a heading\n```\n## Section Two\n",
        )
        .unwrap();
        fs::write(dir.join("notes.xyz"), "plain text only\n").unwrap();

        let r_cs = crate::shell::run_command("outline Sample.cs", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_cs.exit_code, 0);
        assert!(r_cs.stdout.contains("namespace App.Core;"), "out={}", r_cs.stdout);
        assert!(r_cs.stdout.contains("class Engine"), "out={}", r_cs.stdout);
        assert!(r_cs.stdout.contains("record struct Point"), "out={}", r_cs.stdout);
        assert!(r_cs.stdout.contains("delegate Task<int> Handler"), "out={}", r_cs.stdout);

        let r_jv = crate::shell::run_command("outline App.java Main.kt GUIDE.md", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_jv.exit_code, 0);
        assert!(r_jv.stdout.contains("record User"), "out={}", r_jv.stdout);
        assert!(r_jv.stdout.contains("data class Item"), "out={}", r_jv.stdout);
        assert!(r_jv.stdout.contains("suspend fun <T> load"), "out={}", r_jv.stdout);
        assert!(r_jv.stdout.contains("# Title"), "out={}", r_jv.stdout);
        assert!(r_jv.stdout.contains("## Section Two"), "out={}", r_jv.stdout);
        assert!(!r_jv.stdout.contains("# not a heading"), "fenced comment leaked: {}", r_jv.stdout);
        assert!(!looks_like_code_symbol("# Title"), "Markdown heading must not pollute looks_like_code_symbol");

        let r_unsup = crate::shell::run_command("outline notes.xyz", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_unsup.exit_code, 0);
        assert!(r_unsup.stdout.is_empty());
        assert!(
            r_unsup.stderr.contains("outline: no outline rules for .xyz"),
            "stderr={}",
            r_unsup.stderr
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn jq_arg_and_argjson_variable_bindings_issue104() {
        let dir = std::env::temp_dir().join(format!("fastsh_jq_args104_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cwd_s = dir.to_string_lossy().to_string();

        // 1. Exact Issue #104 repros (single-quoted, double-quoted escaped \$x, Codex CLI JSONL range)
        let r1 = crate::shell::run_command(
            r#"echo '{"a":1}' | jq --argjson x 1 '.a == $x'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r1.exit_code, 0, "stderr={}", r1.stderr);
        assert!(r1.used_builtin);
        assert_eq!(r1.stdout.trim(), "true");

        let r2 = crate::shell::run_command(
            r#"echo '{"a":"hi"}' | jq --arg x hi '.a == $x'"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r2.exit_code, 0, "stderr={}", r2.stderr);
        assert!(r2.used_builtin);
        assert_eq!(r2.stdout.trim(), "true");

        let r3 = crate::shell::run_command(
            r#"echo "{\"a\":1}" | jq --argjson x 1 ".a == \$x""#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r3.exit_code, 0, "stderr={}", r3.stderr);
        assert!(r3.used_builtin);
        assert_eq!(r3.stdout.trim(), "true");

        fs::write(
            dir.join("data.jsonl"),
            "{\"ts\":1796756000}\n{\"ts\":1796756273}\n{\"ts\":1796757000}\n{\"ts\":1796757481}\n{\"ts\":1796758000}\n",
        )
        .unwrap();
        let r4 = crate::shell::run_command(
            r#"jq -s --argjson start 1796756273 --argjson end 1796757481 '([.[] | select(.ts >= $start and .ts <= $end)]) | length' data.jsonl"#,
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r4.exit_code, 0, "stderr={}", r4.stderr);
        assert!(r4.used_builtin);
        assert_eq!(r4.stdout.trim(), "3");

        // 2. Types, dash-prefixed values, dynamic keys, shorthand `{$a, $b}`, `$ARGS.named`, overrides, trailing flags
        let cases = [
            (r#"jq --argjson n -5 -n '$n + 10'"#, "5"),
            (r#"jq --arg flag -v -nc '$flag'"#, "\"-v\""),
            (
                r#"jq --argjson obj '{"k":[10,20]}' -n '$obj.k[1]'"#,
                "20",
            ),
            (
                r#"jq --argjson b true --argjson nl null --argjson f 1.5 -nc '[$b, $nl, $f]'"#,
                "[true,null,1.5]",
            ),
            (
                r#"jq --arg k foo --argjson v 9 -nc '{($k): $v}'"#,
                "{\"foo\":9}",
            ),
            (
                r#"jq --arg a hi --argjson b 2 -nc '{$a, $b}'"#,
                "{\"a\":\"hi\",\"b\":2}",
            ),
            (
                r#"jq --arg a hi --argjson b 2 -nc '$ARGS.named'"#,
                "{\"a\":\"hi\",\"b\":2}",
            ),
            // jq 1.7: the first binding of a duplicated name wins
            (
                r#"jq --arg x first --argjson x 99 -nc '$x, $ARGS.named'"#,
                "\"first\"\n{\"x\":\"first\"}",
            ),
            (
                r#"jq --argjson x 99 --arg x last -nc '$x'"#,
                "99",
            ),
            // `$ARGS` stays built-in; a user `ARGS` binding only lands in `named`
            (
                r#"jq --arg ARGS foo -nc '$ARGS'"#,
                "{\"positional\":[],\"named\":{\"ARGS\":\"foo\"}}",
            ),
            // Non-identifier names are accepted and reachable via `$ARGS.named`
            (
                r#"jq --arg 1bad foo --arg my-key v -nc '$ARGS.named'"#,
                "{\"1bad\":\"foo\",\"my-key\":\"v\"}",
            ),
            // `{$k: v}` uses the value of `$k` as the key; `$x?` is a plain lookup
            (r#"jq --arg a k -nc '{$a: 2}'"#, "{\"k\":2}"),
            (r#"jq --argjson x '[1]' -nc '$x?, $x[0]?, -$x[0]'"#, "[1]\n1\n-1"),
            (r#"jq --arg if 1 -nc '$if'"#, "\"1\""),
            (r#"jq -nc '$x' --arg x after"#, "\"after\""),
        ];
        for (cmd, expected) in cases {
            let res = crate::shell::run_command(cmd, Some(&cwd_s), None)
                .await
                .unwrap();
            assert_eq!(res.exit_code, 0, "cmd={cmd} stderr={}", res.stderr);
            assert!(res.used_builtin, "cmd={cmd} fell back to external");
            assert_eq!(res.stdout.trim(), expected, "cmd={cmd}");
        }

        // 3. Invalid JSON, missing values, undefined vars, bare `$`, non-string `{$k: v}` key.
        // `PATH=""` pins the built-in so a host `jq` on PATH cannot take the fallback.
        let err_cases = [
            (r#"jq -n --argjson x '{bad' '$x'"#, 2, "invalid JSON"),
            (r#"jq -n --argjson x '1 2' '$x'"#, 2, "invalid JSON"),
            (r#"jq -n --argjson x '' '$x'"#, 2, "invalid JSON"),
            ("jq --arg x", 2, "requires 2 arguments"),
            ("jq --argjson", 2, "requires 2 arguments"),
            (r#"jq -n --arg 1bad foo '$1bad'"#, 3, "expected variable name"),
            (r#"jq -n --arg ARGS foo '$ARGS == "foo"' -e"#, 1, ""),
            (r#"jq -n '$nope'"#, 3, "$nope is not defined"),
            (r#"printf '' | PATH="" jq '$nope'"#, 3, "$nope is not defined"),
            ("jq -n '$'", 3, "expected variable name"),
            (r#"jq -n --argjson a 1 '{$a: 2}'"#, 5, "cannot use number as object key"),
        ];
        for (cmd, code, needle) in err_cases {
            let cmd = if cmd.starts_with("printf") {
                cmd.to_string()
            } else {
                format!("PATH=\"\" {cmd}")
            };
            let res = crate::shell::run_command(&cmd, Some(&cwd_s), None)
                .await
                .unwrap();
            assert_eq!(res.exit_code, code, "cmd={cmd} stderr={}", res.stderr);
            assert!(
                res.stderr.contains(needle),
                "cmd={cmd} expected {needle:?} in stderr={:?}",
                res.stderr
            );
        }

        // 4. Help output lists `--arg` and `--argjson`
        let r_help = crate::shell::run_command("jq --help", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_help.exit_code, 0);
        assert!(r_help.stdout.contains("--arg <name> <val>"), "out={}", r_help.stdout);
        assert!(r_help.stdout.contains("--argjson <name> <val>"), "out={}", r_help.stdout);

        // 5. Filters beyond the built-in subset fall back to a host `jq` (with stdin intact);
        //    compilable filters stay built-in and depth-limit rejections stay fail-closed.
        let bin_dir = dir.join("bin");
        fs::create_dir_all(&bin_dir).unwrap();
        write_shim(
            &bin_dir,
            "jq",
            "@echo off\r\nset /p LINE=\r\necho external_jq %* stdin=%LINE%\r\n",
            "read LINE\necho external_jq $* stdin=$LINE\n",
        );
        let path_prefix = format!(
            "{}{PATH_SEP}{}",
            bin_dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let r_fb = crate::shell::run_command(
            &format!(r#"echo piped_in | PATH="{path_prefix}" jq --arg x hi '. as $v | $x'"#),
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_fb.exit_code, 0, "stderr={}", r_fb.stderr);
        assert!(r_fb.used_external, "stderr={}", r_fb.stderr);
        assert!(r_fb.stdout.contains("external_jq"), "out={}", r_fb.stdout);
        assert!(r_fb.stdout.contains("stdin=piped_in"), "out={}", r_fb.stdout);
        assert!(r_fb.stderr.contains("unsupported jq filter"), "stderr={}", r_fb.stderr);

        let r_env = crate::shell::run_command(
            &format!(r#"PATH="{path_prefix}" jq -n '$ENV.PATH'"#),
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert!(r_env.used_external, "stderr={}", r_env.stderr);
        assert!(r_env.stdout.contains("external_jq"), "out={}", r_env.stdout);

        let r_native = crate::shell::run_command(
            &format!(r#"PATH="{path_prefix}" jq --arg x hi -n '$x'"#),
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_native.exit_code, 0, "stderr={}", r_native.stderr);
        assert!(!r_native.used_external);
        assert_eq!(r_native.stdout.trim(), "\"hi\"");

        let deep = vec!["1"; 13_001].join("+");
        let r_deep = crate::shell::run_command(
            &format!(r#"PATH="{path_prefix}" jq -n '{deep}'"#),
            Some(&cwd_s),
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_deep.exit_code, 3, "stderr={}", r_deep.stderr);
        assert!(!r_deep.used_external);
        assert!(r_deep.stderr.contains("maximum depth"), "stderr={}", r_deep.stderr);

        let _ = fs::remove_dir_all(&dir);
    }
}
