// SPDX-License-Identifier: LGPL-2.1-or-later
// Copyright (c) Institut National de Recherche en Informatique et en Automatique
// (INRIA): the CompCert 3.17 sources this file is ported from.
// Copyright (c) 2026 Meta Platforms, Inc. and affiliates: the Rust port.
//
// MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file is a Rust port
// of `export/ExportDriver.ml` (through
// `tools/lgpl-exporter/ExportSexpLgplDriver.ml`) of CompCert 3.17, written for
// csyntax2sexp-rs and changed since 2026-11-23 (the date of each change: the
// version history of the development repository). It is distributed solely
// under LGPL-2.1-or-later (the GNU Lesser General Public License, version 2.1
// or, at your option, any later version); the INRIA Non-Commercial License
// Agreement named in CompCert's original notices does not apply.

//! `csyntax2sexp-rs`: Rust port of `csyntax2sexp-lgpl`
//! (C file -> CompCert C `Csyntax` program as an s-expression).
//! Driver ported from `tools/lgpl-exporter/ExportSexpLgplDriver.ml`
//! (LGPL, itself adapted from CompCert's `export/ExportDriver.ml`),
//! `tools/lgpl-exporter/Configuration.ml` (x86_64-linux, `gcc -m64 -E`)
//! and the option defaults observed from the reference binary.

mod ast;
mod big;
mod ceval;
mod lexer;
mod init;
mod parser;

use ast::*;
use big::BigInt;
use parser::{GlobKind, Options, Parser, Storage};
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::process::ExitCode;
use std::rc::Rc;

const TOOL_NAME: &str = "csyntax2sexp-lgpl (CompCert 3.17 front end, LGPL subset)";
// The reference usage text (ExportSexpLgplDriver.usage_string).
const USAGE: &str = "csyntax2sexp-lgpl (CompCert 3.17 front end, LGPL subset)
Usage: csyntax2sexp-lgpl [options] <source files>
Recognized source files:
  .c             C source file
  .i or .p       C source file that should not be preprocessed
Processing options:
  -csyntax       Produce the CompCert C (Csyntax) AST  [default, the only mode]
  -canonical-idents  Use canonical numbers to represent identifiers
  -short-idents  Use small, sequential numbers to represent identifiers  (default)
  -malloc-may-fail  Print the declaration of malloc as the ordinary external
                 function EF_external \"malloc\" (default: the builtin EF_malloc)
  -native-calls  Compile printf as an ordinary call, pass structs as ccomp -S
  -E             Preprocess only, send result to standard output
  -o <file>      Generate output in <file>  (default: <source>.sexp)
  -std=<c99|c11|c18>  Language standard passed to the preprocessor (default c99)
  -v             Print the preprocessor command
  -dprepro       Save C file after preprocessing in <source>.i
Preprocessing options (passed to the preprocessor, in order):
  -I<dir> -include <file> -D<symb>[=<val>] -U<symb> -Wp,<opt>[,<opt>...]
  -imacros <file> -idirafter <dir> -isystem <dir> -iquote <dir>
Language support options (-f<name> / -fno-<name>):
  longdouble struct-passing vararg-calls unprototyped unstructured-switch
  packed-structs inline-asm; -fall: all of them; -fnone: none of them
  (defaults: struct-passing, vararg-calls, unprototyped).  Inline assembly
  is rejected by this exporter even under -finline-asm.
Diagnostic options:
  -Wall              Enable all warnings
  -W<warning>        Enable the specific <warning>
  -Wno-<warning>     Disable the specific <warning>
  -Werror            Make all warnings into errors
  -Werror=<warning>  Turn <warning> into an error
  -Wno-error=<warning> Turn <warning> into a warning even if -Werror is
                       specified
  -Wfatal-errors     Turn all errors into fatal errors aborting the compilation
  -fdiagnostics-color Turn on colored diagnostics
  -fno-diagnostics-color Turn of colored diagnostics
  -fmax-errors=<n>   Maximum number of errors to report
  -fdiagnostics-show-option Print the option name with mappable diagnostics
  -fno-diagnostics-show-option Turn of printing of options with mappable
                       diagnostics
Environment:
  CSYNTAX2SEXP_CPP   Preprocessor command (default gcc), run with gcc's
                     options: -m64 -U__GNUC__ -U__SIZEOF_INT128__ -E ...
";

struct Cli {
    output: Option<String>,
    preprocess_only: bool,
    verbose: bool,
    dprepro: bool,
    std_: String,
    prepro_user: Vec<String>,
    opts: Options,
    inputs: Vec<String>,
}

fn fatal(msg: &str) -> ! {
    eprintln!("csyntax2sexp-rs: error: {}", msg);
    std::process::exit(2);
}

fn parse_cli(args: &[String]) -> Result<Cli, String> {
    let mut cli = Cli {
        output: None,
        preprocess_only: false,
        verbose: false,
        dprepro: false,
        std_: "c99".to_string(),
        prepro_user: Vec::new(),
        opts: Options {
            canonical_idents: false,
            malloc_may_fail: false,
            native_calls: false,
            flongdouble: false,
            fstruct_passing: true,
            fvararg_calls: true,
            funprototyped: true,
            funstructured_switch: false,
            fpacked_structs: false,
            finline_asm: false,
        },
        inputs: Vec::new(),
    };
    let lang: Vec<(&str, fn(&mut Options, bool))> = vec![
        ("longdouble", |o, v| o.flongdouble = v),
        ("struct-passing", |o, v| o.fstruct_passing = v),
        ("vararg-calls", |o, v| o.fvararg_calls = v),
        ("unprototyped", |o, v| o.funprototyped = v),
        ("unstructured-switch", |o, v| o.funstructured_switch = v),
        ("packed-structs", |o, v| o.fpacked_structs = v),
        ("inline-asm", |o, v| o.finline_asm = v),
    ];
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let mut handled = true;
        match a.as_str() {
            "-help" | "--help" => {
                print!("{}", USAGE);
                std::process::exit(0);
            }
            "-version" | "--version" => {
                println!("{}", TOOL_NAME);
                std::process::exit(0);
            }
            "-E" => cli.preprocess_only = true,
            "-v" => cli.verbose = true,
            "-dprepro" => cli.dprepro = true,
            "-csyntax" => {}
            "-canonical-idents" => cli.opts.canonical_idents = true,
            "-short-idents" => cli.opts.canonical_idents = false,
            "-malloc-may-fail" => cli.opts.malloc_may_fail = true,
            "-native-calls" => cli.opts.native_calls = true,
            "-fall" => {
                for (_, f) in &lang {
                    f(&mut cli.opts, true);
                }
            }
            "-fnone" => {
                for (_, f) in &lang {
                    f(&mut cli.opts, false);
                }
            }
            "-fbitfields" => {}
            "-o" => {
                i += 1;
                match args.get(i) {
                    Some(v) => cli.output = Some(v.clone()),
                    None => return Err("option -o needs an argument".into()),
                }
            }
            "-I" | "-D" | "-U" | "-include" | "-imacros" | "-idirafter" | "-isystem"
            | "-iquote" => {
                i += 1;
                match args.get(i) {
                    Some(v) => {
                        cli.prepro_user.push(a.clone());
                        cli.prepro_user.push(v.clone());
                    }
                    None => return Err(format!("option {} needs an argument", a)),
                }
            }
            // (the reference's warnings are not all reproduced: turning
            // them into errors is refused rather than ignored)
            "-Werror" => return Err("option -Werror is not supported by this exporter".to_string()),
            "-Wfatal-errors" | "-fdiagnostics-color" | "-fno-diagnostics-color"
            | "-Wall" | "-w" | "-fdiagnostics-show-option" | "-fno-diagnostics-show-option" => {}
            _ => {
                handled = false;
            }
        }
        if handled {
            i += 1;
            continue;
        }
        if let Some(rest) = a.strip_prefix("-o") {
            if !rest.is_empty() {
                cli.output = Some(rest.to_string());
                i += 1;
                continue;
            }
        }
        if let Some(rest) = a.strip_prefix("-std=") {
            match rest {
                "c99" | "c11" | "c18" => cli.std_ = rest.to_string(),
                other => {
                    return Err(format!(
                        "-std={}: not a supported C standard (c99, c11 or c18)",
                        other
                    ))
                }
            }
            i += 1;
            continue;
        }
        if a == "-std=c99" || a == "-std=c11" || a == "-std=c18" {
            i += 1;
            continue;
        }
        if let Some(rest) = a.strip_prefix("-Wp,") {
            for part in rest.split(',') {
                cli.prepro_user.push(part.to_string());
            }
            i += 1;
            continue;
        }
        if (a.starts_with("-I") || a.starts_with("-D") || a.starts_with("-U")) && a.len() > 2 {
            cli.prepro_user.push(a.clone());
            i += 1;
            continue;
        }
        let mut lang_done = false;
        for (name, f) in &lang {
            if a == &format!("-f{}", name) {
                f(&mut cli.opts, true);
                lang_done = true;
                break;
            }
            if a == &format!("-fno-{}", name) {
                f(&mut cli.opts, false);
                lang_done = true;
                break;
            }
        }
        if lang_done {
            i += 1;
            continue;
        }
        if a.starts_with("-Werror=") {
            return Err(format!("option {} is not supported by this exporter", a));
        }
        if a.starts_with("-W") || a.starts_with("-fmax-errors") || a.starts_with("-fdiagnostics-format=") {
            i += 1;
            continue;
        }
        if a.starts_with('-') {
            return Err(format!("Unknown option `{}'", a));
        }
        // input file
        cli.inputs.push(a.clone());
        i += 1;
    }
    Ok(cli)
}

fn compcert_prepro_options(std_: &str) -> Vec<String> {
    [
        &format!("-std={}", std_),
        "-D__COMPCERT__",
        "-D__COMPCERT_MAJOR__=3",
        "-D__COMPCERT_MINOR__=17",
        "-D__COMPCERT_VERSION__=317",
        "-U__STDC_IEC_559_COMPLEX__",
        "-D__STDC_NO_ATOMICS__",
        "-D__STDC_NO_COMPLEX__",
        "-D__STDC_NO_THREADS__",
        "-D__STDC_NO_VLA__",
        "-D__COMPCERT_WCHAR_TYPE__=int",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect()
}

/// The preprocessor's output read from its standard output: no scratch
/// file, so nothing is left behind on failure, abort or timeout.
fn preprocess_capture(cli: &Cli, source: &str) -> Result<Vec<u8>, String> {
    preprocess_run(cli, source, None, true)
}

fn preprocess(cli: &Cli, source: &str, dest: Option<&str>) -> Result<(), String> {
    preprocess_run(cli, source, dest, false).map(|_| ())
}

/// The preprocessor command: `$CSYNTAX2SEXP_CPP` when set and non-empty,
/// else `gcc` (the reference's `Configuration.prepro`).  It is run with
/// gcc's options (`-m64 -E ...`), so it must accept them.
fn preprocessor() -> String {
    std::env::var("CSYNTAX2SEXP_CPP")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "gcc".to_string())
}

fn preprocess_run(cli: &Cli, source: &str, dest: Option<&str>, capture: bool) -> Result<Vec<u8>, String> {
    let cpp = preprocessor();
    let mut cmd: Vec<String> = vec![cpp.clone(), "-m64".into(), "-U__GNUC__".into(), "-U__SIZEOF_INT128__".into(), "-E".into()];
    cmd.extend(compcert_prepro_options(&cli.std_));
    cmd.extend(cli.prepro_user.iter().cloned());
    cmd.push(source.to_string());
    if cli.verbose {
        let shown = cmd
            .iter()
            .map(|c| format!("'{}'", c.replace('\'', "'\\''")))
            .collect::<Vec<_>>()
            .join(" ");
        match dest {
            Some(d) => eprintln!("+ {} > '{}'", shown, d),
            None => eprintln!("+ {}", shown),
        }
    }
    let status = match dest {
        Some(d) => {
            let out = std::fs::File::create(d)
                .map_err(|e| format!("cannot create {}: {}", d, e))?;
            std::process::Command::new(&cmd[0])
                .args(&cmd[1..])
                .stdout(out)
                .status()
        }
        None if capture => {
            let r = std::process::Command::new(&cmd[0])
                .args(&cmd[1..])
                .stderr(std::process::Stdio::inherit())
                .output();
            match r {
                Ok(o) if o.status.success() => return Ok(o.stdout),
                Ok(o) => Ok(o.status),
                Err(e) => Err(e),
            }
        }
        None => std::process::Command::new(&cmd[0]).args(&cmd[1..]).status(),
    };
    match status {
        Ok(s) if s.success() => Ok(Vec::new()),
        Ok(s) => Err(format!(
            "preprocessor command failed with exit code {} (use -v to see invocation)",
            s.code().unwrap_or(1)
        )),
        Err(e) => Err(format!("cannot run the preprocessor {}: {}", cpp, e)),
    }
}

fn output_file(cli: &Cli, source: &str) -> String {
    if let Some(o) = &cli.output {
        return o.clone();
    }
    let base = match source.rfind('.') {
        Some(idx) if idx > source.rfind('/').map(|x| x + 1).unwrap_or(0) => &source[..idx],
        _ => source,
    };
    format!("{}.sexp", base)
}

/// OCaml's `caml_hash_mix_string` + final mix (runtime/hash.c of OCaml
/// 4.14, MurmurHash3-based), i.e. `Hashtbl.hash` of a string, in
/// [0, 2^30).  Needed to reproduce the iteration order of C2C's
/// `stringTable`/`wstringTable` (hence the order of the string-literal
/// globals in the output).
pub fn ocaml_hash_string(s: &[u8]) -> u32 {
    fn mix(mut h: u32, mut d: u32) -> u32 {
        d = d.wrapping_mul(0xcc9e2d51);
        d = d.rotate_left(15);
        d = d.wrapping_mul(0x1b873593);
        h ^= d;
        h = h.rotate_left(13);
        h = h.wrapping_mul(5).wrapping_add(0xe6546b64);
        h
    }
    let mut h: u32 = 0;
    let len = s.len();
    let mut i = 0;
    while i + 4 <= len {
        let w = u32::from_le_bytes([s[i], s[i + 1], s[i + 2], s[i + 3]]);
        h = mix(h, w);
        i += 4;
    }
    match len & 3 {
        3 => {
            let w = ((s[i + 2] as u32) << 16) | ((s[i + 1] as u32) << 8) | (s[i] as u32);
            h = mix(h, w);
        }
        2 => {
            let w = ((s[i + 1] as u32) << 8) | (s[i] as u32);
            h = mix(h, w);
        }
        1 => {
            h = mix(h, s[i] as u32);
        }
        _ => {}
    }
    h ^= len as u32;
    h ^= h >> 16;
    h = h.wrapping_mul(0x85ebca6b);
    h ^= h >> 13;
    h = h.wrapping_mul(0xc2b2ae35);
    h ^= h >> 16;
    h & 0x3fffffff
}

/// The order in which `Hashtbl.fold (fun s id l -> def :: l)` lists the
/// keys of `C2C.stringTable` (created with `Hashtbl.create 47`, keys
/// added in creation order): buckets traversed in increasing index,
/// each chain newest-first, and the fold conses, so the result is the
/// reverse of the traversal.
pub fn ocaml_hashtbl_fold_order(keys_in_creation_order: &[Vec<u8>]) -> Vec<Vec<u8>> {
    hashtbl_fold_order_by(keys_in_creation_order, |k| ocaml_hash_string(k))
}

/// `ocaml_hashtbl_fold_order` for any key type, given `Hashtbl.hash`.
pub fn hashtbl_fold_order_by<K: Clone + PartialEq>(
    keys_in_creation_order: &[K],
    hash: impl Fn(&K) -> u32,
) -> Vec<K> {
    let mut capacity: usize = 64; // Hashtbl.create 47 -> 64 buckets
    let mut buckets: Vec<Vec<K>> = vec![Vec::new(); capacity];
    let mut count = 0usize;
    for k in keys_in_creation_order {
        let idx = (hash(k) as usize) % capacity;
        if buckets[idx].iter().any(|x| x == k) {
            continue;
        }
        buckets[idx].insert(0, k.clone());
        count += 1;
        if count > 2 * capacity {
            // insert_bucket walks the chain and conses *after* recursing,
            // so the original order is preserved in the new chain
            let mut nb: Vec<Vec<K>> = vec![Vec::new(); capacity * 2];
            for chain in buckets.iter() {
                for k in chain.iter().rev() {
                    let idx = (hash(k) as usize) % (capacity * 2);
                    nb[idx].insert(0, k.clone());
                }
            }
            buckets = nb;
            capacity *= 2;
        }
    }
    let mut traversal: Vec<K> = Vec::new();
    for chain in &buckets {
        for k in chain {
            traversal.push(k.clone());
        }
    }
    traversal.reverse();
    traversal
}

/// `Hashtbl.hash` of a key `(s, ik)` of `C2C.wstringTable` (`s` an
/// `int64 list`, `ik` a constant constructor of `C.ikind`): OCaml 4.14's
/// `caml_hash` (runtime/hash.c), breadth first over at most 100 values
/// and 10 meaningful ones; blocks mix their header, immediates their
/// tagged value, `Int64` its custom hash (high ^ low word).
pub fn ocaml_hash_wkey(codes: &[u32], kind: lexer::CharKind) -> u32 {
    fn mix(mut h: u32, mut d: u32) -> u32 {
        d = d.wrapping_mul(0xcc9e2d51);
        d = d.rotate_left(15);
        d = d.wrapping_mul(0x1b873593);
        h ^= d;
        h = h.rotate_left(13);
        h.wrapping_mul(5).wrapping_add(0xe6546b64)
    }
    #[derive(Clone, Copy)]
    enum V {
        Pair,
        List(usize),
        Imm(i64),
        I64(u32),
    }
    // C.ikind: IBool IChar ISChar IUChar IInt IUInt IShort IUShort ...
    let ik: i64 = match kind {
        lexer::CharKind::Int => 4,
        lexer::CharKind::UInt => 5,
        lexer::CharKind::UShort => 7,
    };
    let header: u32 = 2 << 10; // a block of 2 fields, tag 0, color cleared
    let mut queue: Vec<V> = vec![V::Pair];
    let (mut rd, mut num, mut h) = (0usize, 10i32, 0u32);
    let push = |q: &mut Vec<V>, v: V| {
        if q.len() < 100 {
            q.push(v)
        }
    };
    while rd < queue.len() && num > 0 {
        let v = queue[rd];
        rd += 1;
        match v {
            V::Pair => {
                h = mix(h, header);
                push(&mut queue, V::List(0));
                push(&mut queue, V::Imm(ik));
            }
            V::List(k) if k >= codes.len() => {
                h = mix(h, 1); // [] = Val_int(0)
                num -= 1;
            }
            V::List(k) => {
                h = mix(h, header);
                push(&mut queue, V::I64(codes[k]));
                push(&mut queue, V::List(k + 1));
            }
            V::Imm(n) => {
                let d = 2 * n + 1;
                h = mix(h, ((d >> 32) ^ (d >> 63) ^ d) as u32);
                num -= 1;
            }
            V::I64(c) => {
                h = mix(h, c);
                num -= 1;
            }
        }
    }
    h ^= h >> 16;
    h = h.wrapping_mul(0x85ebca6b);
    h ^= h >> 13;
    h = h.wrapping_mul(0xc2b2ae35);
    h ^= h >> 16;
    h & 0x3fffffff
}

// ---------- the builtin environment (C2C.builtins + CBuiltins) ---------

pub struct BuiltinDef {
    name: &'static str,
    args: Vec<Type>,
    res: Type,
    vararg: bool,
    external: bool, // EF_external instead of EF_builtin (__builtin_debug)
}

fn na(t: Type) -> Type {
    t
}
pub fn builtin_defs() -> Vec<BuiltinDef> {
    use parser::*;
    let pvoid = || t_ptr(t_void());
    let pchar = || t_ptr(t_char());
    vec![
        BuiltinDef { name: "__builtin_ais_annot", args: vec![pchar()], res: t_void(), vararg: true, external: false },
        BuiltinDef { name: "__builtin_bswap64", args: vec![t_long(Sign::Unsigned)], res: t_long(Sign::Unsigned), vararg: false, external: false },
        BuiltinDef { name: "__builtin_bswap", args: vec![t_uint()], res: t_uint(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_bswap32", args: vec![t_uint()], res: t_uint(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_bswap16", args: vec![t_int(IntSize::I16, Sign::Unsigned)], res: t_int(IntSize::I16, Sign::Unsigned), vararg: false, external: false },
        BuiltinDef { name: "__builtin_clz", args: vec![t_uint()], res: t_int32(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_clzl", args: vec![t_long(Sign::Unsigned)], res: t_int32(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_clzll", args: vec![t_long(Sign::Unsigned)], res: t_int32(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_ctz", args: vec![t_uint()], res: t_int32(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_ctzl", args: vec![t_long(Sign::Unsigned)], res: t_int32(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_ctzll", args: vec![t_long(Sign::Unsigned)], res: t_int32(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fabs", args: vec![t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fabsf", args: vec![t_float()], res: t_float(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fsqrt", args: vec![t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_sqrt", args: vec![t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_memcpy_aligned", args: vec![pvoid(), pvoid(), t_long(Sign::Unsigned), t_long(Sign::Unsigned)], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_sel", args: vec![t_bool()], res: t_void(), vararg: true, external: false },
        BuiltinDef { name: "__builtin_annot", args: vec![pchar()], res: t_void(), vararg: true, external: false },
        BuiltinDef { name: "__builtin_annot_intval", args: vec![pchar(), t_int32()], res: t_int32(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_membar", args: vec![], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_va_start", args: vec![pvoid()], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_va_arg", args: vec![pvoid(), t_uint()], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_va_copy", args: vec![pvoid(), pvoid()], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_va_end", args: vec![pvoid()], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_unreachable", args: vec![], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_expect", args: vec![t_long(Sign::Signed), t_long(Sign::Signed)], res: t_long(Sign::Signed), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fmax", args: vec![t_double(), t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fmin", args: vec![t_double(), t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fmadd", args: vec![t_double(), t_double(), t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fmsub", args: vec![t_double(), t_double(), t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fnmadd", args: vec![t_double(), t_double(), t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_fnmsub", args: vec![t_double(), t_double(), t_double()], res: t_double(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_read16_reversed", args: vec![t_ptr(t_int(IntSize::I16, Sign::Unsigned))], res: t_int(IntSize::I16, Sign::Unsigned), vararg: false, external: false },
        BuiltinDef { name: "__builtin_read32_reversed", args: vec![t_ptr(t_uint())], res: t_uint(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_write16_reversed", args: vec![t_ptr(t_int(IntSize::I16, Sign::Unsigned)), t_int(IntSize::I16, Sign::Unsigned)], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_write32_reversed", args: vec![t_ptr(t_uint()), t_uint()], res: t_void(), vararg: false, external: false },
        BuiltinDef { name: "__builtin_debug", args: vec![t_int32()], res: t_void(), vararg: true, external: true },
    ]
}

fn builtin_cc(vararg: bool, nargs: usize) -> CallConv {
    CallConv {
        vararg: if vararg {
            Some(BigInt::from_i128(nargs as i128))
        } else {
            None
        },
        unproto: false,
        structret: false,
    }
}

pub fn helper_defs() -> Vec<(String, Vec<Type>, Type)> {
    use parser::*;
    vec![
        ("__compcert_va_int32".into(), vec![t_ptr(t_void())], t_uint()),
        ("__compcert_va_int64".into(), vec![t_ptr(t_void())], t_long(Sign::Unsigned)),
        ("__compcert_va_float64".into(), vec![t_ptr(t_void())], t_double()),
        ("__compcert_va_composite".into(), vec![t_ptr(t_void()), t_long(Sign::Unsigned)], t_ptr(t_void())),
        ("__compcert_i64_dtos".into(), vec![t_double()], t_long(Sign::Signed)),
        ("__compcert_i64_dtou".into(), vec![t_double()], t_long(Sign::Unsigned)),
        ("__compcert_i64_stod".into(), vec![t_long(Sign::Signed)], t_double()),
        ("__compcert_i64_utod".into(), vec![t_long(Sign::Unsigned)], t_double()),
        ("__compcert_i64_stof".into(), vec![t_long(Sign::Signed)], t_float()),
        ("__compcert_i64_utof".into(), vec![t_long(Sign::Unsigned)], t_float()),
        ("__compcert_i64_sdiv".into(), vec![t_long(Sign::Signed), t_long(Sign::Signed)], t_long(Sign::Signed)),
        ("__compcert_i64_udiv".into(), vec![t_long(Sign::Unsigned), t_long(Sign::Unsigned)], t_long(Sign::Unsigned)),
        ("__compcert_i64_smod".into(), vec![t_long(Sign::Signed), t_long(Sign::Signed)], t_long(Sign::Signed)),
        ("__compcert_i64_umod".into(), vec![t_long(Sign::Unsigned), t_long(Sign::Unsigned)], t_long(Sign::Unsigned)),
        ("__compcert_i64_shl".into(), vec![t_long(Sign::Signed), t_int32()], t_long(Sign::Signed)),
        ("__compcert_i64_shr".into(), vec![t_long(Sign::Unsigned), t_int32()], t_long(Sign::Unsigned)),
        ("__compcert_i64_sar".into(), vec![t_long(Sign::Signed), t_int32()], t_long(Sign::Signed)),
        ("__compcert_i64_smulh".into(), vec![t_long(Sign::Signed), t_long(Sign::Signed)], t_long(Sign::Signed)),
        ("__compcert_i64_umulh".into(), vec![t_long(Sign::Unsigned), t_long(Sign::Unsigned)], t_long(Sign::Unsigned)),
    ]
}

// ---------- assembly (C2C.convertProgram) ------------------------------

fn collect_expr_names(e: &Expr, out: &mut Vec<String>) {
    match e {
        Expr::Var(n, _) => out.push(n.clone()),
        Expr::Field(a, m, _) => {
            collect_expr_names(a, out);
            out.push(m.clone());
        }
        Expr::ValOf(a, _) | Expr::Deref(a, _) | Expr::AddrOf(a, _) | Expr::Cast(a, _)
        | Expr::UnOp(_, a, _) | Expr::PostIncr(_, a, _) => collect_expr_names(a, out),
        Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _)
        | Expr::Assign(a, b, _) | Expr::Comma(a, b, _) => {
            collect_expr_names(a, out);
            collect_expr_names(b, out);
        }
        Expr::AssignOp(_, a, b, _, _) => {
            collect_expr_names(a, out);
            collect_expr_names(b, out);
        }
        Expr::Cond(a, b, c, _) => {
            collect_expr_names(a, out);
            collect_expr_names(b, out);
            collect_expr_names(c, out);
        }
        Expr::Call(f, args, _) => {
            collect_expr_names(f, out);
            for a in args {
                collect_expr_names(a, out);
            }
        }
        Expr::Builtin(_, _, args, _) => {
            for a in args {
                collect_expr_names(a, out);
            }
        }
        Expr::Paren(a, _, _) => collect_expr_names(a, out),
        _ => {}
    }
}

fn collect_stmt_names(s: &Stmt, out: &mut Vec<String>) {
    match s {
        Stmt::Do(e) => collect_expr_names(e, out),
        Stmt::Seq(a, b) => {
            collect_stmt_names(a, out);
            collect_stmt_names(b, out);
        }
        Stmt::If(e, a, b) => {
            collect_expr_names(e, out);
            collect_stmt_names(a, out);
            collect_stmt_names(b, out);
        }
        Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
            collect_expr_names(e, out);
            collect_stmt_names(a, out);
        }
        Stmt::For(i, e, inc, b) => {
            collect_stmt_names(i, out);
            collect_expr_names(e, out);
            collect_stmt_names(inc, out);
            collect_stmt_names(b, out);
        }
        Stmt::Return(Some(e)) => collect_expr_names(e, out),
        Stmt::Switch(e, cases) => {
            collect_expr_names(e, out);
            for (_, st) in cases {
                collect_stmt_names(st, out);
            }
        }
        Stmt::Label(l, s) => {
            out.push(l.clone());
            collect_stmt_names(s, out);
        }
        Stmt::Goto(l) => out.push(l.clone()),
        Stmt::Case(_, s) | Stmt::Default(s) => collect_stmt_names(s, out),
        _ => {}
    }
}

/// Names in the order C2C's conversion interns them inside a
/// statement/expression (OCaml right-to-left application order,
/// statements sequenced by `let`): the order of the string-literal
/// numbering (`rename_walk_*`), extended to every identifier the
/// conversion touches, with labels interned after their statement
/// (constructor-argument evaluation) and gotos directly.
fn intern_names_expr(e: &Expr, out: &mut Vec<String>) {
    // Tags of this expression's type are interned too (C2C converts
    // expression types), so that a tag that occurs only inside an
    // expression (a cast to an incomplete composite) still gets an
    // atom in sequential mode.
    let mut tags = Vec::new();
    collect_type_names(&e.ty(), &mut tags);
    out.extend(tags);
    match e {
        Expr::Var(n, _) => out.push(n.clone()),
        Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _)
        | Expr::AddrOf(a, _) | Expr::Cast(a, _) | Expr::UnOp(_, a, _)
        | Expr::PostIncr(_, a, _) => intern_names_expr(a, out),
        // a subscript: `let e1' = convertExpr e1 and e2' = ...` (C2C)
        Expr::BinOp(_, a, b, Type::Ptr(_, at)) if at.index => {
            intern_names_expr(a, out);
            intern_names_expr(b, out);
        }
        Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _)
        | Expr::Comma(a, b, _) => {
            intern_names_expr(b, out);
            intern_names_expr(a, out);
        }
        Expr::Assign(a, b, _) | Expr::AssignOp(_, a, b, _, _) => {
            intern_names_expr(a, out);
            intern_names_expr(b, out);
        }
        Expr::Cond(c, a, b, _) => {
            intern_names_expr(b, out);
            intern_names_expr(a, out);
            intern_names_expr(c, out);
        }
        Expr::Call(f, args, _) => {
            for a in args.iter().rev() {
                intern_names_expr(a, out);
            }
            intern_names_expr(f, out);
        }
        // C2C: `Ebuiltin(ef, targs, convertExprList env args, tres)`;
        // `convertExprList` builds `Econs (convertExpr e1) (rest)`, the
        // rest first: the arguments right to left
        Expr::Builtin(_, _, args, _) => {
            // C2C.convertExprList: right to left, as for calls
            for a in args.iter().rev() {
                intern_names_expr(a, out);
            }
        }
        Expr::Paren(a, _, _) => intern_names_expr(a, out),
        _ => {}
    }
}

fn intern_names_stmt(s: &Stmt, out: &mut Vec<String>) {
    match s {
        Stmt::Do(e) => intern_names_expr(e, out),
        Stmt::Seq(a, b) => {
            intern_names_stmt(a, out);
            intern_names_stmt(b, out);
        }
        Stmt::If(e, a, b) => {
            intern_names_expr(e, out);
            intern_names_stmt(b, out);
            intern_names_stmt(a, out);
        }
        Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
            intern_names_expr(e, out);
            intern_names_stmt(a, out);
        }
        Stmt::For(a, e, b, c) => {
            intern_names_expr(e, out);
            intern_names_stmt(c, out);
            intern_names_stmt(b, out);
            intern_names_stmt(a, out);
        }
        Stmt::Return(Some(e)) => intern_names_expr(e, out),
        Stmt::Switch(e, cs) => {
            intern_names_expr(e, out);
            for (_, x) in cs.iter().rev() {
                intern_names_stmt(x, out);
            }
        }
        Stmt::Label(l, x) => {
            intern_names_stmt(x, out);
            out.push(l.clone());
        }
        Stmt::Case(_, x) | Stmt::Default(x) => intern_names_stmt(x, out),
        Stmt::Goto(l) => out.push(l.clone()),
        _ => {}
    }
}

fn collect_expr_type_tags(e: &Expr, out: &mut Vec<String>) {
    collect_type_names(&e.ty(), out);
    match e {
        Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _) | Expr::AddrOf(a, _)
        | Expr::Cast(a, _) | Expr::UnOp(_, a, _) | Expr::PostIncr(_, a, _) => {
            collect_expr_type_tags(a, out)
        }
        Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _)
        | Expr::Assign(a, b, _) | Expr::Comma(a, b, _) => {
            collect_expr_type_tags(a, out);
            collect_expr_type_tags(b, out);
        }
        Expr::AssignOp(_, a, b, _, _) => {
            collect_expr_type_tags(a, out);
            collect_expr_type_tags(b, out);
        }
        Expr::Cond(a, b, c, _) => {
            collect_expr_type_tags(a, out);
            collect_expr_type_tags(b, out);
            collect_expr_type_tags(c, out);
        }
        Expr::Call(f, args, _) => {
            collect_expr_type_tags(f, out);
            for a in args {
                collect_expr_type_tags(a, out);
            }
        }
        Expr::Builtin(_, tys, args, _) => {
            for t in tys {
                collect_type_names(t, out);
            }
            for a in args {
                collect_expr_type_tags(a, out);
            }
        }
        Expr::SizeOf(t, _) | Expr::AlignOf(t, _) => collect_type_names(t, out),
        Expr::Paren(a, tc, _) => {
            collect_expr_type_tags(a, out);
            collect_type_names(tc, out);
        }
        _ => {}
    }
}

fn collect_stmt_type_tags(s: &Stmt, out: &mut Vec<String>) {
    match s {
        Stmt::Do(e) => collect_expr_type_tags(e, out),
        Stmt::Seq(a, b) => {
            collect_stmt_type_tags(a, out);
            collect_stmt_type_tags(b, out);
        }
        Stmt::If(e, a, b) => {
            collect_expr_type_tags(e, out);
            collect_stmt_type_tags(a, out);
            collect_stmt_type_tags(b, out);
        }
        Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
            collect_expr_type_tags(e, out);
            collect_stmt_type_tags(a, out);
        }
        Stmt::For(a, e, b, c) => {
            collect_stmt_type_tags(a, out);
            collect_expr_type_tags(e, out);
            collect_stmt_type_tags(b, out);
            collect_stmt_type_tags(c, out);
        }
        Stmt::Return(Some(e)) => collect_expr_type_tags(e, out),
        Stmt::Switch(e, cs) => {
            collect_expr_type_tags(e, out);
            for (_, x) in cs {
                collect_stmt_type_tags(x, out);
            }
        }
        Stmt::Label(_, x) | Stmt::Case(_, x) | Stmt::Default(x) => {
            collect_stmt_type_tags(x, out)
        }
        _ => {}
    }
}

fn collect_type_names(t: &Type, out: &mut Vec<String>) {
    match t {
        Type::Ptr(a, _) => collect_type_names(a, out),
        Type::Array(a, _, _) => collect_type_names(a, out),
        Type::Fun(args, r, _) => {
            for a in args {
                collect_type_names(a, out);
            }
            collect_type_names(r, out);
        }
        Type::Struct(n, _) | Type::Union(n, _) => out.push(n.clone()),
        _ => {}
    }
}

/// The composite tags a global initializer names (Cleanup's
/// references of its C expression tree); `sizeof(e)` contributes the
/// type of `e` only (Elab's `ESizeof`), given by `ty_of`.
pub fn collect_raw_init_tags(
    init: &parser::EInit,
    acc: &mut std::collections::HashSet<String>,
    ty_of: &mut dyn FnMut(&parser::Raw) -> Option<Type>,
) {
    fn walk(
        r: &parser::Raw,
        acc: &mut std::collections::HashSet<String>,
        ty_of: &mut dyn FnMut(&parser::Raw) -> Option<Type>,
    ) {
        match r {
            parser::Raw::Cast(t, e) => {
                let mut ns = Vec::new();
                collect_type_names(t, &mut ns);
                for n in ns {
                    acc.insert(n);
                }
                walk(e, acc, ty_of);
            }
            parser::Raw::SizeofTy(t) | parser::Raw::AlignofTy(t) => {
                let mut ns = Vec::new();
                collect_type_names(t, &mut ns);
                for n in ns {
                    acc.insert(n);
                }
            }
            parser::Raw::Unary(_, e) | parser::Raw::Post(_, e) => walk(e, acc, ty_of),
            parser::Raw::Bin(_, a, b) | parser::Raw::Comma(a, b) => {
                walk(a, acc, ty_of);
                walk(b, acc, ty_of);
            }
            parser::Raw::Tern(a, b, c) => {
                walk(a, acc, ty_of);
                walk(b, acc, ty_of);
                walk(c, acc, ty_of);
            }
            parser::Raw::Assign(_, a, b) => {
                walk(a, acc, ty_of);
                walk(b, acc, ty_of);
            }
            parser::Raw::Call(f, args) => {
                // `__builtin_offsetof(ty, des)`: Elab folds it to a
                // constant, so its type is not a Cleanup reference.
                let is_offsetof = matches!(
                    &**f,
                    parser::Raw::Ident(n, _) if n == "__builtin_offsetof"
                ) || is_constant_p_call(f, args);
                if !is_offsetof {
                    walk(f, acc, ty_of);
                    for a in args {
                        walk(a, acc, ty_of);
                    }
                }
            }
            parser::Raw::SizeofEx(e) => {
                if let Some(t) = ty_of(e) {
                    let mut ns = Vec::new();
                    collect_type_names(&t, &mut ns);
                    acc.extend(ns);
                }
            }
            parser::Raw::Index(a, b) => {
                walk(a, acc, ty_of);
                walk(b, acc, ty_of);
            }
            parser::Raw::Member(e, _, _) => walk(e, acc, ty_of),
            // Cleanup: `ECompound(ty, ie)`: the type and the initializer
            parser::Raw::Compound(t, i, _) => {
                let mut ns = Vec::new();
                collect_type_names(t, &mut ns);
                for n in ns {
                    acc.insert(n);
                }
                for r in i.leaves() {
                    walk(r, acc, ty_of);
                }
            }
            _ => {}
        }
    }
    for r in init.leaves() {
        walk(r, acc, ty_of);
    }
}

/// `__builtin_constant_p(e)`: Elab folds it to an `int` constant and
/// drops `e` (Elab.ml 1952-1960), so `e` references nothing.
pub fn is_constant_p_call(f: &parser::Raw, args: &[parser::Raw]) -> bool {
    args.len() == 1
        && matches!(parser::strip_parens_ref(f), parser::Raw::Ident(n, _) if n == "__builtin_constant_p")
}

/// The identifiers an initializer mentions (Cleanup's references of
/// the C initializer tree: every operand, a constant conditional's
/// untaken arm included; not the operand of `sizeof`).
fn raw_ids(r: &parser::Raw, p: &Parser, out: &mut std::collections::HashSet<usize>) {
    match r {
        parser::Raw::Ident(n, ipos) => {
            if let Some(i) = p.ident_ref_id_at(n, *ipos) {
                out.insert(i);
            }
        }
        parser::Raw::Unary(_, a) | parser::Raw::Post(_, a) => raw_ids(a, p, out),
        parser::Raw::Bin(_, a, b)
        | parser::Raw::Assign(_, a, b)
        | parser::Raw::Index(a, b)
        | parser::Raw::Comma(a, b) => {
            raw_ids(a, p, out);
            raw_ids(b, p, out);
        }
        parser::Raw::Tern(a, b, c) => {
            raw_ids(a, p, out);
            raw_ids(b, p, out);
            raw_ids(c, p, out);
        }
        parser::Raw::Call(f, args) => {
            // `__builtin_offsetof` folds to a constant:
            // neither its type nor its (member-name)
            // designator is a reference.
            let is_offsetof = matches!(
                &**f,
                parser::Raw::Ident(n, _) if n == "__builtin_offsetof"
            ) || is_constant_p_call(f, args);
            if !is_offsetof {
                raw_ids(f, p, out);
                for a in args {
                    raw_ids(a, p, out);
                }
            }
        }
        parser::Raw::Cast(t, a) => {
            let mut s = std::collections::HashSet::new();
            type_tag_ids(t, &mut s);
            out.extend(s);
            raw_ids(a, p, out);
        }
        parser::Raw::SizeofTy(t) | parser::Raw::AlignofTy(t) => {
            let mut s = std::collections::HashSet::new();
            type_tag_ids(t, &mut s);
            out.extend(s);
        }
        // Elab: `ESizeof` of the operand's type
        parser::Raw::SizeofEx(_) => {}
        parser::Raw::Member(a, _, _) => raw_ids(a, p, out),
        // Cleanup: `ECompound(ty, ie)`; after Unblock, the static
        // variable made for it
        parser::Raw::Compound(t, i, uid) => {
            if let Some(id) = p.cl_globals.get(uid).and_then(|(n, _)| parser::id_of(n)) {
                out.insert(id);
            }
            let mut s = std::collections::HashSet::new();
            type_tag_ids(t, &mut s);
            out.extend(s);
            init_ids(i, p, out);
        }
        _ => {}
    }
}
pub fn init_ids(i: &parser::EInit, p: &Parser, out: &mut std::collections::HashSet<usize>) {
    for r in i.leaves() {
        raw_ids(r, p, out);
    }
}

/// The identifiers of the composite tags of a type.
fn type_tag_ids(t: &Type, out: &mut std::collections::HashSet<usize>) {
    let mut ns = Vec::new();
    collect_type_names(t, &mut ns);
    for n in ns {
        if let Some(i) = parser::id_of(&n) {
            out.insert(i);
        }
    }
}

/// Cleanup + Rename (cparser/Rename.program) over the events
/// recorded by the parser.  `kept_defs` are the identifiers whose
/// global definitions survived conversion pruning, `kept_comps` the
/// identifiers of printed composites.  Returns the final printed
/// name of every identifier (its base name when never renamed).
fn rename_final_names(
    p: &Parser,
    kept_defs: &std::collections::HashSet<usize>,
    kept_comps: &std::collections::HashSet<usize>,
) -> Vec<String> {
    use parser::RnEvent;
    // ---- Cleanup: reference graph -----------------------------------------
    let mut edges: std::collections::HashMap<usize, std::collections::HashSet<usize>> =
        p.refs_of.clone();
    fn add_tags(t: &Type, out: &mut std::collections::HashSet<usize>) {
        let mut ns = Vec::new();
        collect_type_names(t, &mut ns);
        for n in ns {
            if let Some(i) = parser::id_of(&n) {
                out.insert(i);
            }
        }
    }
    for g in &p.globals {
        let Some(owner) = parser::id_of(&g.name) else { continue };
        let e = edges.entry(owner).or_default();
        add_tags(&g.ty, e);
        match &g.kind {
            GlobKind::FunDef(d) => {
                add_tags(&d.ret, e);
                for (_, t) in d.params.iter().chain(d.vars.iter()) {
                    add_tags(t, e);
                }
                let mut ns = Vec::new();
                collect_stmt_names(&d.body, &mut ns);
                let mut tags = Vec::new();
                collect_stmt_type_tags(&d.body, &mut tags);
                for n in ns.iter().chain(tags.iter()) {
                    if let Some(i) = parser::id_of(n) {
                        e.insert(i);
                    }
                }
            }
            GlobKind::Var(Some(init), _) => {
                match p.init_ref_ids.get(&g.name) {
                    Some(s) => e.extend(s.iter().copied()),
                    None => {
                        let mut s = std::collections::HashSet::new();
                        init_ids(init, p, &mut s);
                        e.extend(s);
                    }
                }
            }
            _ => {}
        }
    }
    for cn in &p.comp_order {
        let Some(owner) = parser::id_of(cn) else { continue };
        if let Some(info) = p.composites.get(cn) {
            let e = edges.entry(owner).or_default();
            for m in &info.def.members {
                let t = match m {
                    Member::Plain(_, t) => Some(t),
                    _ => None,
                };
                if let Some(t) = t {
                    add_tags(t, e);
                }
            }
        }
    }
    for ev in &p.events {
        if let RnEvent::Typedef { id } = ev {
            if let Some(ty) = p.typedefs.get(&p.id_base[*id]) {
                let e = edges.entry(*id).or_default();
                add_tags(ty, e);
            }
        }
    }

    // Cleanup keep rules.
    let visible_decl = |sto: Storage, is_fun: bool| sto == Storage::Default && !is_fun;
    let visible_fundef = |sto: Storage, inline: bool| match sto {
        Storage::Default => !inline,
        Storage::Extern => true,
        _ => false,
    };
    let owner_of = |ev: &RnEvent| -> usize {
        match ev {
            RnEvent::Decl { id, .. } => *id,
            RnEvent::FunDef { id, .. } => *id,
            RnEvent::Typedef { id } => *id,
            RnEvent::CompositeDecl { id } => *id,
            RnEvent::EnumDef { tag, .. } => *tag,
        }
    };
    let mut needed: std::collections::HashSet<usize> = kept_defs.clone();
    needed.extend(kept_comps.iter().copied());
    let mut kept_ev: Vec<bool> = vec![false; p.events.len()];
    loop {
        let mut changed = false;
        for (i, ev) in p.events.iter().enumerate() {
            let keep = match ev {
                RnEvent::Decl { id, sto, is_fun } => {
                    visible_decl(*sto, *is_fun) || needed.contains(id)
                }
                RnEvent::FunDef { id, sto, inline, .. } => {
                    visible_fundef(*sto, *inline) || needed.contains(id)
                }
                RnEvent::Typedef { id } | RnEvent::CompositeDecl { id } => needed.contains(id),
                RnEvent::EnumDef { tag, consts } => {
                    needed.contains(tag) || consts.iter().any(|c| needed.contains(c))
                }
            };
            if keep {
                if needed.insert(owner_of(ev)) {
                    changed = true;
                }
                if !kept_ev[i] {
                    kept_ev[i] = true;
                    changed = true;
                }
                // references of a kept declaration become needed
                let owner = owner_of(ev);
                if let Some(rs) = edges.get(&owner) {
                    for r in rs.clone() {
                        if needed.insert(r) {
                            changed = true;
                        }
                    }
                }
            }
        }
        // what a needed composite without an event (an anonymous one)
        // references is needed too
        let snap: Vec<usize> = needed.iter().copied().collect();
        for n in snap {
            if let Some(rs) = edges.get(&n) {
                for r in rs.clone() {
                    if needed.insert(r) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // ---- Rename ------------------------------------------------------------
    let n = p.id_base.len();
    let mut fin: Vec<Option<String>> = vec![None; n];
    let mut used: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut public: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    // reserve_builtins
    for b in builtin_defs() {
        used.insert(b.name.to_string());
    }
    for (name, _, _) in helper_defs() {
        used.insert(name);
    }
    fn enter_public(
        id: usize,
        p: &Parser,
        fin: &mut Vec<Option<String>>,
        used: &mut std::collections::HashSet<String>,
        public: &mut std::collections::HashMap<String, usize>,
    ) {
        let name = p.id_base[id].clone();
        match public.get(&name) {
            Some(&rep) => {
                let r = fin[rep].clone().unwrap_or_else(|| p.id_base[rep].clone());
                fin[id] = Some(r);
            }
            None => {
                public.insert(name.clone(), id);
                used.insert(name.clone());
                fin[id] = Some(name);
            }
        }
    }
    fn do_rename(
        id: usize,
        p: &Parser,
        fin: &mut Vec<Option<String>>,
        used: &mut std::collections::HashSet<String>,
    ) {
        if fin[id].is_some() {
            return;
        }
        let base = p.id_base[id].clone();
        let new = if base.is_empty() {
            base.clone()
        } else if !used.contains(&base) {
            base.clone()
        } else {
            let mut k = 1;
            loop {
                let cand = format!("{}__{}", base, k);
                if !used.contains(&cand) {
                    break cand;
                }
                k += 1;
            }
        };
        if !new.is_empty() {
            used.insert(new.clone());
        }
        fin[id] = Some(new);
    }
    // reserve_public
    for (i, ev) in p.events.iter().enumerate() {
        if !kept_ev[i] {
            continue;
        }
        match ev {
            RnEvent::Decl { id, sto, .. } | RnEvent::FunDef { id, sto, .. }
                if matches!(sto, Storage::Default | Storage::Extern) =>
            {
                enter_public(*id, p, &mut fin, &mut used, &mut public)
            }
            _ => {}
        }
    }
    // globdecls traversal
    for (i, ev) in p.events.iter().enumerate() {
        if !kept_ev[i] {
            continue;
        }
        match ev {
            RnEvent::Decl { id, .. } => do_rename(*id, p, &mut fin, &mut used),
            RnEvent::Typedef { id } => do_rename(*id, p, &mut fin, &mut used),
            RnEvent::CompositeDecl { id } => do_rename(*id, p, &mut fin, &mut used),
            RnEvent::EnumDef { tag, consts } => {
                do_rename(*tag, p, &mut fin, &mut used);
                for c in consts {
                    do_rename(*c, p, &mut fin, &mut used);
                }
            }
            RnEvent::FunDef { id, params, locals, .. } => {
                do_rename(*id, p, &mut fin, &mut used);
                // params then locals, with an env local to the fundef
                let mut f_used = used.clone();
                for pid in params.iter().chain(locals.iter()) {
                    if fin[*pid].is_some() {
                        continue;
                    }
                    let base = p.id_base[*pid].clone();
                    let new = if base.is_empty() || !f_used.contains(&base) {
                        base.clone()
                    } else {
                        let mut k = 1;
                        loop {
                            let cand = format!("{}__{}", base, k);
                            if !f_used.contains(&cand) {
                                break cand;
                            }
                            k += 1;
                        }
                    };
                    if !new.is_empty() {
                        f_used.insert(new.clone());
                    }
                    fin[*pid] = Some(new);
                }
            }
        }
    }
    (0..n)
        .map(|i| fin[i].clone().unwrap_or_else(|| p.id_base[i].clone()))
        .collect()
}

/// Replace every `\u{1}I<id>` identifier in names reachable from
/// `defs`/`types` by its final printed name.
fn subst_idents_in_program(
    defs: &mut [(String, GlobDef, bool)],
    types: &mut [Composite],
    fin: &[String],
) {
    fn rn(s: &mut String, fin: &[String]) {
        if let Some(i) = parser::id_of(s) {
            if let Some(f) = fin.get(i) {
                *s = f.clone();
            }
        }
    }
    fn rt(t: &mut Type, fin: &[String]) {
        match t {
            Type::Ptr(a, _) | Type::Array(a, _, _) => rt(a, fin),
            Type::Fun(args, r, _) => {
                for a in args.iter_mut() {
                    rt(a, fin);
                }
                rt(r, fin);
            }
            Type::Struct(id, _) | Type::Union(id, _) => rn(id, fin),
            _ => {}
        }
    }
    fn re(e: &mut Expr, fin: &[String]) {
        match e {
            Expr::Plus(a) => re(a, fin),
            Expr::Var(n, t) => {
                rn(n, fin);
                rt(t, fin);
            }
            Expr::Field(a, _, t) => {
                re(a, fin);
                rt(t, fin);
            }
            Expr::ValOf(a, t) | Expr::Deref(a, t) | Expr::AddrOf(a, t) | Expr::Cast(a, t)
            | Expr::UnOp(_, a, t) | Expr::PostIncr(_, a, t) => {
                re(a, fin);
                rt(t, fin);
            }
            Expr::BinOp(_, a, b, t)
            | Expr::SeqAnd(a, b, t)
            | Expr::SeqOr(a, b, t)
            | Expr::Assign(a, b, t)
            | Expr::Comma(a, b, t) => {
                re(a, fin);
                re(b, fin);
                rt(t, fin);
            }
            Expr::AssignOp(_, a, b, t1, t2) => {
                re(a, fin);
                re(b, fin);
                rt(t1, fin);
                rt(t2, fin);
            }
            Expr::Cond(a, b, c, t) => {
                re(a, fin);
                re(b, fin);
                re(c, fin);
                rt(t, fin);
            }
            Expr::SizeOf(t, t2) | Expr::AlignOf(t, t2) => {
                rt(t, fin);
                rt(t2, fin);
            }
            Expr::Call(f, args, t) => {
                re(f, fin);
                for a in args.iter_mut() {
                    re(a, fin);
                }
                rt(t, fin);
            }
            Expr::Builtin(_, tys, args, t) => {
                for x in tys.iter_mut() {
                    rt(x, fin);
                }
                for a in args.iter_mut() {
                    re(a, fin);
                }
                rt(t, fin);
            }
            Expr::Paren(a, tc, t) => {
                re(a, fin);
                rt(tc, fin);
                rt(t, fin);
            }
            Expr::Val(_, t) => rt(t, fin),
            Expr::Loc(_, _, _, t) => rt(t, fin),
        }
    }
    fn rs(s: &mut Stmt, fin: &[String]) {
        match s {
            Stmt::Do(e) => re(e, fin),
            Stmt::Seq(a, b) => {
                rs(a, fin);
                rs(b, fin);
            }
            Stmt::If(e, a, b) => {
                re(e, fin);
                rs(a, fin);
                rs(b, fin);
            }
            Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
                re(e, fin);
                rs(a, fin);
            }
            Stmt::For(a, e, b, c) => {
                rs(a, fin);
                re(e, fin);
                rs(b, fin);
                rs(c, fin);
            }
            Stmt::Return(Some(e)) => re(e, fin),
            Stmt::Switch(e, cs) => {
                re(e, fin);
                for (_, x) in cs.iter_mut() {
                    rs(x, fin);
                }
            }
            Stmt::Label(_, x) | Stmt::Case(_, x) | Stmt::Default(x) => rs(x, fin),
            _ => {}
        }
    }
    for (name, g, _) in defs.iter_mut() {
        rn(name, fin);
        match g {
            GlobDef::Fun(FunDef::Internal(f)) => {
                rt(&mut f.ret, fin);
                for (n, t) in f.params.iter_mut().chain(f.vars.iter_mut()) {
                    rn(n, fin);
                    rt(t, fin);
                }
                rs(&mut f.body, fin);
            }
            GlobDef::Fun(FunDef::External(ef, args, res, _)) => {
                match ef {
                    ExtFun::External(n, _)
                    | ExtFun::Builtin(n, _)
                    | ExtFun::Runtime(n, _)
                    | ExtFun::InlineAsm(n, _, _) => rn(n, fin),
                    _ => {}
                }
                for t in args.iter_mut() {
                    rt(t, fin);
                }
                rt(res, fin);
            }
            GlobDef::Var(v) => {
                rt(&mut v.ty, fin);
                for i in v.init.iter_mut() {
                    if let InitData::AddrOf(n, _) = i {
                        rn(n, fin);
                    }
                }
            }
        }
    }
    for c in types.iter_mut() {
        rn(&mut c.id, fin);
        for m in c.members.iter_mut() {
            if let Member::Plain(_, t) = m {
                rt(t, fin);
            }
        }
    }
}

fn convert_program(
    p: &mut Parser,
    source: &str,
    opts: &Options,
) -> Result<(Program, Ctx), String> {
    use parser::*;
    // cleanupGlobals: choose one definition per name
    let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, g) in p.globals.iter().enumerate() {
        by_name.entry(g.name.clone()).or_default().push(i);
    }
    let mut keep_idx: HashSet<usize> = HashSet::new();
    for (_name, idxs) in &by_name {
        // cleanupGlobals errors on duplicate strong definitions
        // (two fundefs, or two non-extern initialized variables).
        let n_fundefs = idxs
            .iter()
            .filter(|&&i| matches!(p.globals[i].kind, GlobKind::FunDef(_)))
            .count();
        let n_inits = idxs
            .iter()
            .filter(|&&i| {
                matches!(&p.globals[i].kind, GlobKind::Var(Some(_), _))
                    && p.globals[i].storage != Storage::Extern
            })
            .count();
        if n_fundefs > 1 || n_inits > 1 {
            let g2 = &p.globals[idxs[idxs.len() - 1]];
            return Err(format!(
                "{}:{}: error: multiple definitions of `{}`",
                source,
                g2.line,
                parser::id_of(_name)
                    .map(|i| p.id_base.get(i).cloned().unwrap_or_default())
                    .unwrap_or_else(|| _name.clone())
            ));
        }
        // priority: FunDef > Var with init > Var without > FunDecl (last)
        let chosen = idxs
            .iter()
            .copied()
            .find(|&i| matches!(p.globals[i].kind, GlobKind::FunDef(_)))
            .or_else(|| {
                idxs.iter().copied().find(|&i| {
                    matches!(&p.globals[i].kind, GlobKind::Var(Some(_), _))
                })
            })
            .or_else(|| {
                // C2C.cleanupGlobals scans the program from the end and
                // keeps the first acceptable one: the last tentative
                // definition (C2C.ml 1454-1474)
                idxs.iter().rev().copied().find(|&i| {
                    matches!(&p.globals[i].kind, GlobKind::Var(None, _))
                        && p.globals[i].storage != Storage::Extern
                })
            })
            .or_else(|| {
                // (C2C.cleanupGlobals: an `extern` declaration gives way
                // to a non-extern one, the last of them)
                idxs.iter().rev().copied().find(|&i| p.globals[i].storage != Storage::Extern)
            })
            .or_else(|| idxs.last().copied());
        if let Some(c) = chosen {
            keep_idx.insert(c);
        }
    }
    let kept: Vec<Glob> = p
        .globals
        .iter()
        .enumerate()
        .filter(|(i, _)| keep_idx.contains(i))
        .map(|(_, g)| g.clone())
        .collect();
    // Tentative declarations complete each other: an incomplete array
    // takes its extent from a later complete declaration of the same
    // variable (e.g. `int a[]; int a[3];`), and a completion-less
    // later one does not shrink it back.
    let mut kept: Vec<Glob> = kept
        .into_iter()
        .map(|g| {
            let completed = match (&g.kind, &g.ty) {
                (GlobKind::Var(..), Type::Array(el, sz, at)) if *sz == BigInt::zero() => {
                    p.globals
                        .iter()
                        // (a block-scope `extern` declaration's type is
                        // not the file scope's: C2C keeps the
                        // non-extern declaration)
                        .filter(|g2| g2.name == g.name && g2.storage != Storage::Extern)
                        .find_map(|g2| match &g2.ty {
                            Type::Array(el2, n, at2) if el2 == el && *n != BigInt::zero() => {
                                Some(Type::Array(el2.clone(), n.clone(), at2.clone()))
                            }
                            _ => None,
                        })
                        .map(|t| t.with_attr(at.clone()))
                }
                _ => None,
            };
            match completed {
                Some(t) => {
                    let kind = match &g.kind {
                        GlobKind::Var(i, _) => GlobKind::Var(i.clone(), t.clone()),
                        other => other.clone(),
                    };
                    Glob { ty: t, kind, ..g }
                }
                None => g,
            }
        })
        .collect();

    // Convert every remaining global; Cleanup.program pruning is
    // done afterwards (below), so that references of each definition
    // can decide its survival.  Conversion errors are recorded per
    // definition and only reported if the definition survives.
    let mut conv_errors: HashMap<String, String> = HashMap::new();
    // Sections.get_attr_section (common/Sections.ml 190-199), for the
    // variables and the function definitions (C2C.ml 1185, 1265)
    for g in &kept {
        if matches!(g.kind, GlobKind::FunDecl) {
            continue;
        }
        let msg = match p.sections_of.get(&g.name).map(|v| v.as_slice()) {
            Some([None]) => "'section' attribute requires a string",
            Some(v) if v.len() > 1 => "ambiguous 'section' attribute",
            _ => continue,
        };
        conv_errors.insert(g.name.clone(), format!("{}:{}: error: {}", source, g.line, msg));
    }
    // convert globals to GlobDefs
    let mut user_defs: Vec<(String, GlobDef, bool)> = Vec::new(); // (name, def, is_static)
    for g in kept.iter_mut() {
        let g = &mut *g;
        match &mut g.kind {
            GlobKind::FunDef(data) => {
                if p.asm_funs.contains(&g.name) {
                    conv_errors.insert(
                        g.name.clone(),
                        if opts.finline_asm {
                            "unsupported feature: inline 'asm' statement (not supported by csyntax2sexp-lgpl)"
                        } else {
                            "unsupported feature: inline 'asm' statement (consider adding option [-finline-asm])"
                        }
                        .to_string(),
                    );
                }
                user_defs.push((
                    g.name.clone(),
                    GlobDef::Fun(FunDef::Internal(Function {
                        ret: data.ret.clone(),
                        cc: data.cc.clone(),
                        params: data.params.clone(),
                        vars: data.vars.clone(),
                        // (moved: `kept` needs no function body from
                        // here on)
                        body: std::mem::replace(&mut data.body, Stmt::Skip),
                    })),
                    g.storage == Storage::Static,
                ));
            }
            GlobKind::FunDecl => {
                // StructPassing (transf_type): composite-returning
                // functions take the destination pointer and return void
                let fty = if opts.fstruct_passing { parser::structret_type(&g.ty) } else { g.ty.clone() };
                let (args, res, cc) = match &fty {
                    Type::Fun(a, r, cc) => (a.clone(), (**r).clone(), cc.clone()),
                    _ => continue,
                };
                let base_name = parser::id_of(&g.name)
                    .map(|i| p.id_base.get(i).cloned().unwrap_or_default())
                    .unwrap_or_else(|| g.name.clone());
                let ef = if base_name == "malloc" {
                    ExtFun::Malloc
                } else if base_name == "free" {
                    ExtFun::Free
                } else if base_name.starts_with("__builtin_")
                    && builtin_defs().iter().any(|b| b.name == base_name)
                {
                    ExtFun::Builtin(
                        g.name.clone(),
                        parser::signature_of(&args, &res, &cc),
                    )
                } else {
                    ExtFun::External(
                        g.name.clone(),
                        parser::signature_of(&args, &res, &cc),
                    )
                };
                // C2C.convertFundecl registers no atom information, so
                // `atom_is_static` is false: a static function declared
                // but never defined is public
                user_defs.push((
                    g.name.clone(),
                    GlobDef::Fun(FunDef::External(ef, args, res, cc)),
                    false,
                ));
            }
            GlobKind::Var(init, ty) => {
                // StructPassing.transf_decl
                let ty0 = ty;
                let sty;
                let ty = if opts.fstruct_passing {
                    sty = parser::structret_type(ty0);
                    &sty
                } else {
                    ty0
                };
                // C2C.convertGlobvar (C2C.ml 1266-1268): at most
                // 0xFFFF_FFFF bytes
                if p.is_complete(ty) && p.sizeof(ty).map_or(false, |sz| sz > 0xFFFF_FFFF) {
                    let base = parser::id_of(&g.name)
                        .map(|i| p.id_base.get(i).cloned().unwrap_or_default())
                        .unwrap_or_else(|| g.name.clone());
                    conv_errors.insert(
                        g.name.clone(),
                        format!("{}:{}: error: '{}' is too big", source, g.line, base),
                    );
                }
                // C2C.convertGlobvar (C2C.ml 1269-1270): a non-extern
                // variable of incomplete type (`int a[];` never completed)
                if g.storage != Storage::Extern && !p.is_complete(ty) {
                    let base = parser::id_of(&g.name)
                        .map(|i| p.id_base.get(i).cloned().unwrap_or_default())
                        .unwrap_or_else(|| g.name.clone());
                    conv_errors.insert(
                        g.name.clone(),
                        format!("{}:{}: error: '{}' has incomplete type", source, g.line, base),
                    );
                }
                if g.storage == Storage::Extern && init.is_none() {
                    // an extern declaration with no definition anywhere is
                    // kept only when referenced; it prints with no init
                    user_defs.push((
                        g.name.clone(),
                        GlobDef::Var(GlobVar {
                            ty: ty.clone(),
                            init: vec![],
                            readonly: g.readonly && !ty.quals_of_type().volatile,
                            volatile: ty.quals_of_type().volatile,
                        }),
                        false,
                    ));
                    continue;
                }
                let init_data = match init {
                    None => {
                        let sz = p.sizeof(ty).unwrap_or(0);
                        vec![InitData::Space(BigInt::from_i128(sz))]
                    }
                    Some(raw) => match p.transl_init(&g.name, ty, &raw.clone()) {
                        Ok(v) => v,
                        Err(e) => {

                            conv_errors.insert(
                                g.name.clone(),
                                format!(
                                    "{}:{}: error: initializer element is not a compile-time constant ({})",
                                    source, g.line, e.msg
                                ),
                            );
                            vec![]
                        }
                    },
                };
                // C2C.convertGlobvar: `volatile` and `const` among
                // Cutil.attributes_of_type of the declared type
                let vol = ty.quals_of_type().volatile;
                user_defs.push((
                    g.name.clone(),
                    GlobDef::Var(GlobVar {
                        ty: ty.clone(),
                        init: init_data,
                        readonly: g.readonly && !vol,
                        volatile: vol,
                    }),
                    g.storage == Storage::Static,
                ));
            }
        }
    }

    let mut surviving_init_tags: HashSet<String> = HashSet::new();
    // Cleanup.program pruning: keep visible definitions and those
    // referenced (transitively) from kept ones.  Visible: non-static,
    // non-inline function *definitions* and default-storage variables.
    {
        let all_user_names: HashSet<String> =
            user_defs.iter().map(|(n, _, _)| n.clone()).collect();
        let glob_by_name: HashMap<String, &Glob> =
            kept.iter().map(|g| (g.name.clone(), g)).collect();
        let mut needed: HashSet<String> = HashSet::new();
        for g in &kept {
            // Cleanup.visible_fundef keeps extern definitions
            // (including extern inline) unconditionally.
            let visible = match &g.kind {
                GlobKind::FunDef(_) => {
                    g.storage == Storage::Extern
                        || (g.storage != Storage::Static && !g.inline)
                }
                GlobKind::FunDecl => p.visible_fun_decls.contains(&g.name),
                GlobKind::Var(_, _) => g.storage == Storage::Default,
            };
            if visible {
                needed.insert(g.name.clone());
            }
        }
        let mut refs_of: HashMap<String, HashSet<String>> = HashMap::new();
        for (n, d, _) in &user_defs {
            let mut r: HashSet<String> = HashSet::new();
            match d {
                GlobDef::Fun(FunDef::Internal(f)) => {
                    let mut ns = Vec::new();
                    collect_stmt_names(&f.body, &mut ns);
                    for x in ns {
                        r.insert(x);
                    }
                }
                GlobDef::Var(v) => {
                    for i in &v.init {
                        if let InitData::AddrOf(x, _) = i {
                            r.insert(x.clone());
                        }
                    }
                    if let Some(GlobKind::Var(Some(init), _)) = glob_by_name.get(n).map(|g| &g.kind) {
                        let ids = match p.init_ref_ids.get(n) {
                            Some(s) => s.clone(),
                            None => {
                                let mut ids = HashSet::new();
                                init_ids(init, p, &mut ids);
                                ids
                            }
                        };
                        r.extend(ids.into_iter().map(parser::id_str));
                    }
                }
                GlobDef::Fun(FunDef::External(..)) => {}
            }
            // identifier-level uses recorded by the parser (e.g. the
            // `printf` builtin's implicit EVar reference)
            if let Some(owner) = parser::id_of(n) {
                if let Some(ids) = p.refs_of.get(&owner) {
                    for &i in ids {
                        r.insert(parser::id_str(i));
                    }
                }
            }
            refs_of.insert(n.clone(), r);
        }
        loop {
            let mut added = false;
            let snapshot: Vec<String> = needed.iter().cloned().collect();
            for n in &snapshot {
                if let Some(rs) = refs_of.get(n) {
                    for r in rs {
                        if all_user_names.contains(r) && needed.insert(r.clone()) {
                            added = true;
                        }
                    }
                }
            }
            if !added {
                break;
            }
        }
        let _ = glob_by_name;
        user_defs.retain(|(n, _, _)| needed.contains(n));
        // composite tags used by surviving variables' initializers
        for g in &kept {
            if !needed.contains(&g.name) {
                continue;
            }
            if let GlobKind::Var(Some(init), _) = &g.kind {
                match p.init_tag_names.get(&g.name) {
                    Some(t) => surviving_init_tags.extend(t.iter().cloned()),
                    None => collect_raw_init_tags(init, &mut surviving_init_tags, &mut |_| None),
                }
            }
        }
        // conversion errors of surviving definitions are fatal
        for (n, _, _) in &user_defs {
            if let Some(e) = conv_errors.get(n) {
                return Err(e.clone());
            }
        }
    }

    // composites in definition order, pruned to those referenced
    let mut types: Vec<Composite> = {
        let mut wanted: HashSet<String> = surviving_init_tags.clone();
        fn want_types(t: &Type, wanted: &mut HashSet<String>) {
            let mut ns = Vec::new();
            collect_type_names(t, &mut ns);
            for n in ns {
                wanted.insert(n);
            }
        }
        fn want_expr_types(e: &Expr, wanted: &mut HashSet<String>) {
            want_types(&e.ty(), wanted);
            match e {
                Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _)
                | Expr::AddrOf(a, _) | Expr::Cast(a, _) | Expr::UnOp(_, a, _)
                | Expr::PostIncr(_, a, _) => want_expr_types(a, wanted),
                Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _)
                | Expr::Assign(a, b, _) | Expr::Comma(a, b, _) => {
                    want_expr_types(a, wanted);
                    want_expr_types(b, wanted);
                }
                Expr::AssignOp(_, a, b, _, _) => {
                    want_expr_types(a, wanted);
                    want_expr_types(b, wanted);
                }
                Expr::Cond(a, b, c, _) => {
                    want_expr_types(a, wanted);
                    want_expr_types(b, wanted);
                    want_expr_types(c, wanted);
                }
                Expr::Call(f, args, _) => {
                    want_expr_types(f, wanted);
                    for a in args {
                        want_expr_types(a, wanted);
                    }
                }
                Expr::Builtin(_, _, args, _) => {
                    for a in args {
                        want_expr_types(a, wanted);
                    }
                }
                Expr::SizeOf(t, _) | Expr::AlignOf(t, _) => want_types(t, wanted),
                Expr::Paren(a, tc, _) => {
                    want_expr_types(a, wanted);
                    want_types(tc, wanted);
                }
                _ => {}
            }
            if let Expr::Builtin(_, tys, _, _) = e {
                for t in tys {
                    want_types(t, wanted);
                }
            }
        }
        fn want_stmt_types(s: &Stmt, wanted: &mut HashSet<String>) {
            match s {
                Stmt::Do(e) => want_expr_types(e, wanted),
                Stmt::Seq(a, b) => {
                    want_stmt_types(a, wanted);
                    want_stmt_types(b, wanted);
                }
                Stmt::If(e, a, b) => {
                    want_expr_types(e, wanted);
                    want_stmt_types(a, wanted);
                    want_stmt_types(b, wanted);
                }
                Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
                    want_expr_types(e, wanted);
                    want_stmt_types(a, wanted);
                }
                Stmt::For(a, e, b, c) => {
                    want_stmt_types(a, wanted);
                    want_expr_types(e, wanted);
                    want_stmt_types(b, wanted);
                    want_stmt_types(c, wanted);
                }
                Stmt::Return(Some(e)) => want_expr_types(e, wanted),
                Stmt::Switch(e, cs) => {
                    want_expr_types(e, wanted);
                    for (_, s) in cs {
                        want_stmt_types(s, wanted);
                    }
                }
                Stmt::Label(_, s) => want_stmt_types(s, wanted),
                Stmt::Case(_, s) | Stmt::Default(s) => want_stmt_types(s, wanted),
                _ => {}
            }
        }
        for (_, d, _) in &user_defs {
            match d {
                GlobDef::Fun(FunDef::Internal(f)) => {
                    want_types(&f.ret, &mut wanted);
                    for (_, t) in f.params.iter().chain(f.vars.iter()) {
                        want_types(t, &mut wanted);
                    }
                    want_stmt_types(&f.body, &mut wanted);
                }
                GlobDef::Fun(FunDef::External(_, args, res, _)) => {
                    for t in args {
                        want_types(t, &mut wanted);
                    }
                    want_types(res, &mut wanted);
                }
                GlobDef::Var(v) => want_types(&v.ty, &mut wanted),
            }
        }
        // Cleanup also keeps what the folded constant expressions name:
        // the values of the enumerations kept (an enumerator or the
        // enumeration used), the `case` labels, through typedefs
        let mut enum_tags: HashSet<usize> = HashSet::new();
        let mut const_tag: HashMap<usize, usize> = HashMap::new();
        for ev in &p.events {
            if let parser::RnEvent::EnumDef { tag, consts } = ev {
                enum_tags.insert(*tag);
                for c in consts {
                    const_tag.insert(*c, *tag);
                }
            }
        }
        let typedef_ids: HashSet<usize> = p.typedef_ids.values().copied().collect();
        // (id, everything it names is referenced): an enumeration's
        // values and what they name, `case` labels; otherwise (a kept
        // definition, a composite: their code and members are seen
        // elsewhere) only enumerations and typedefs
        let mut seen: HashSet<(usize, bool)> = HashSet::new();
        let mut work: Vec<(usize, bool)> = Vec::new();
        let mut push = |x: (usize, bool), work: &mut Vec<(usize, bool)>| {
            if seen.insert(x) {
                work.push(x);
            }
        };
        for (n, _, _) in &user_defs {
            if let Some(id) = parser::id_of(n) {
                push((id, false), &mut work);
                if let Some(rs) = p.case_refs.get(&id) {
                    for &r in rs {
                        push((r, true), &mut work);
                    }
                }
            }
        }
        for n in wanted.iter() {
            if let Some(id) = parser::id_of(n) {
                push((id, false), &mut work);
            }
        }
        while let Some((n, full)) = work.pop() {
            let name = parser::id_str(n);
            let is_comp = p.composites.contains_key(&name);
            if is_comp {
                wanted.insert(name.clone());
            }
            if let Some(&t) = const_tag.get(&n) {
                push((t, true), &mut work);
            }
            let full = (full && !is_comp) || enum_tags.contains(&n);
            if let Some(rs) = p.refs_of.get(&n) {
                for &r in rs {
                    if full || enum_tags.contains(&r) || const_tag.contains_key(&r) || typedef_ids.contains(&r) {
                        push((r, full), &mut work);
                    }
                }
            }
            if full && typedef_ids.contains(&n) {
                if let Some(ty) = p.typedefs.get(&p.id_base[n]) {
                    let mut ns = Vec::new();
                    collect_type_names(ty, &mut ns);
                    for x in ns {
                        if let Some(i) = parser::id_of(&x) {
                            push((i, true), &mut work);
                        }
                    }
                }
            }
        }
        // member types of wanted composites (transitively)
        loop {
            let mut added = false;
            let snapshot: Vec<String> = wanted.iter().cloned().collect();
            for n in &snapshot {
                if let Some(info) = p.composites.get(n) {
                    for m in &info.def.members {
                        let t = match m {
                            Member::Plain(_, t) => Some(t.clone()),
                            _ => None,
                        };
                        if let Some(t) = t {
                            let before = wanted.len();
                            want_types(&t, &mut wanted);
                            added |= wanted.len() != before;
                        }
                    }
                }
            }
            if !added {
                break;
            }
        }
        p.comp_order
            .iter()
            .filter_map(|n| p.composites.get(n))
            .filter(|c| c.complete && wanted.contains(&c.def.id))
            .map(|c| {
                // StructPassing.transf_composite: the member types
                let mut d = c.def.clone();
                if opts.fstruct_passing {
                    for m in d.members.iter_mut() {
                        if let Member::Plain(_, t) = m {
                            *t = parser::structret_type(t);
                        }
                    }
                }
                d
            })
            .collect()
    };

    // PackedStructs / C2C.convertCompositedef errors of the surviving
    // composites
    for c in &types {
        if let Some(e) = p.comp_errors.get(&c.id) {
            return Err(e.clone());
        }
    }

    // The expressions of each surviving global initializer, as C2C
    // converts them (convertInit / convertInitList: the items
    // back-to-front), for the interning and string-literal orders:
    // every operand counts, a constant conditional's untaken arm
    // included.  `None` if one cannot be elaborated here.
    let mut init_exprs: HashMap<String, Option<Vec<Expr>>> = {
        let inits: Vec<(String, parser::EInit)> = p
            .globals
            .iter()
            .filter_map(|g| match &g.kind {
                GlobKind::Var(Some(i), _) => Some((g.name.clone(), i.clone())),
                _ => None,
            })
            .collect();
        let mut m = HashMap::new();
        let defined: std::collections::HashSet<&str> = user_defs.iter().map(|(x, _, _)| x.as_str()).collect();
        for (n, i) in inits {
            if !defined.contains(n.as_str()) {
                continue;
            }
            // the leaves as elaborated at the declaration, in their scope
            let _ = &i;
            let es: Option<Vec<Expr>> = p
                .init_leaf_exprs
                .get(&n)
                .and_then(|v| v.iter().rev().map(|r| r.clone().ok()).collect());
            m.insert(n, es);
        }
        m
    };
    // Cleanup + Rename: decide the printed name of every identifier,
    // then substitute the encodings in the surviving program.
    let mut fin_all: Vec<String> = Vec::new();
    {
        let kept_defs: std::collections::HashSet<usize> = user_defs
            .iter()
            .filter_map(|(n, _, _)| parser::id_of(n))
            .collect();
        let kept_comps: std::collections::HashSet<usize> = types
            .iter()
            .filter_map(|c| parser::id_of(&c.id))
            .collect();
        let fin = rename_final_names(p, &kept_defs, &kept_comps);
        // C2C's rewrites by name see Rename's names: a call through a
        // block-scope identifier that Rename renamed is an ordinary call
        // (elaborated again with these identities: `RERUN`)
        // (both ways: a rewritten call through a renamed identifier, an
        // ordinary call through one that keeps its name)
        let key = |id: usize, n: &str| (p.id_tok[id], n.to_string());
        let mut add = Vec::new();
        let mut remove = Vec::new();
        for (id, n, rw) in &p.name_rewrite_log {
            let renamed = fin.get(*id).map_or(false, |f| f != n);
            if *rw && renamed {
                add.push(key(*id, n));
            } else if !*rw && !renamed {
                remove.push(key(*id, n));
            }
        }
        if !add.is_empty() || !remove.is_empty() {
            p.rerun_no_rewrite = Some((add, remove));
            return Err(RERUN.to_string());
        }
        subst_idents_in_program(&mut user_defs, &mut types, &fin);
        fin_all = fin.clone();
        // the same substitution in the initializer expressions, carried
        // as the bodies of temporary functions
        let mut tmp: Vec<(String, GlobDef, bool)> = init_exprs
            .drain()
            .map(|(n, es)| {
                let body = match &es {
                    Some(es) => es.iter().rev().fold(Stmt::Skip, |acc, e| {
                        Stmt::Seq(Box::new(Stmt::Do(e.clone())), Box::new(acc))
                    }),
                    None => Stmt::Break,
                };
                let f = Function {
                    ret: Type::Void(VQ::default()),
                    cc: CallConv::default(),
                    params: vec![],
                    vars: vec![],
                    body,
                };
                (n, GlobDef::Fun(FunDef::Internal(f)), false)
            })
            .collect();
        subst_idents_in_program(&mut tmp, &mut [], &fin);
        for (n, d, _) in tmp {
            let es = match d {
                GlobDef::Fun(FunDef::Internal(f)) => {
                    let mut out = Vec::new();
                    let mut st = f.body;
                    let mut ok = true;
                    loop {
                        match st {
                            Stmt::Seq(a, b) => {
                                if let Stmt::Do(e) = *a {
                                    out.push(e);
                                }
                                st = *b;
                            }
                            Stmt::Break => {
                                ok = false;
                                break;
                            }
                            _ => break,
                        }
                    }
                    if ok { Some(out) } else { None }
                }
                _ => None,
            };
            init_exprs.insert(n, es);
        }
    }

    // String literals: assign `__stringlit_N` in the order the
    // surviving definitions encounter them (C2C's conversion order),
    // then rewrite the placeholders and build the literal globals.
    fn is_placeholder(n: &str) -> bool {
        n.starts_with("\u{1}S") || n.starts_with("\u{1}W")
    }
    fn rename_walk_expr(e: &Expr, seen: &mut Vec<String>) {
        // C2C converts expressions with OCaml's right-to-left
        // application evaluation: in `f (convert a) (convert b)` the
        // *right* conversion runs first.  Statements use explicit
        // let bindings (source order) except where noted.
        match e {
            Expr::Var(n, _) => {
                if is_placeholder(n) && !seen.contains(n) {
                    seen.push(n.clone());
                }
            }
            Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _)
            | Expr::AddrOf(a, _) | Expr::Cast(a, _) | Expr::UnOp(_, a, _)
            | Expr::PostIncr(_, a, _) => rename_walk_expr(a, seen),
            Expr::BinOp(_, a, b, Type::Ptr(_, at)) if at.index => {
                rename_walk_expr(a, seen);
                rename_walk_expr(b, seen);
            }
            Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _)
            | Expr::Comma(a, b, _) => {
                rename_walk_expr(b, seen);
                rename_walk_expr(a, seen);
            }
            Expr::Assign(a, b, _) | Expr::AssignOp(_, a, b, _, _) => {
                // let-bound in C2C: lvalue first, then the rhs
                rename_walk_expr(a, seen);
                rename_walk_expr(b, seen);
            }
            Expr::Cond(c, a, b, _) => {
                rename_walk_expr(b, seen);
                rename_walk_expr(a, seen);
                rename_walk_expr(c, seen);
            }
            Expr::Call(f, args, _) => {
                for a in args.iter().rev() {
                    rename_walk_expr(a, seen);
                }
                rename_walk_expr(f, seen);
            }
            Expr::Builtin(_, _, args, _) => {
                // C2C.convertExprList builds `Econs(convertExpr e1,
                // convertExprList el)`: the constructor's arguments are
                // evaluated right to left, so the last argument first
                // (as for calls)
                for a in args.iter().rev() {
                    rename_walk_expr(a, seen);
                }
            }
            Expr::Paren(a, _, _) => rename_walk_expr(a, seen),
            _ => {}
        }
    }
    fn rename_walk_stmt(s: &Stmt, seen: &mut Vec<String>) {
        match s {
            Stmt::Do(e) => rename_walk_expr(e, seen),
            Stmt::Seq(a, b) => {
                rename_walk_stmt(a, seen);
                rename_walk_stmt(b, seen);
            }
            Stmt::If(e, a, b) => {
                rename_walk_expr(e, seen);
                rename_walk_stmt(b, seen);
                rename_walk_stmt(a, seen);
            }
            Stmt::While(e, a) => {
                rename_walk_expr(e, seen);
                rename_walk_stmt(a, seen);
            }
            Stmt::DoWhile(e, a) => {
                rename_walk_expr(e, seen);
                rename_walk_stmt(a, seen);
            }
            Stmt::For(a, e, b, c) => {
                rename_walk_expr(e, seen);
                rename_walk_stmt(c, seen);
                rename_walk_stmt(b, seen);
                rename_walk_stmt(a, seen);
            }
            Stmt::Return(Some(e)) => rename_walk_expr(e, seen),
            Stmt::Switch(e, cs) => {
                rename_walk_expr(e, seen);
                // C2C.convertSwitch converts the last segment first
                for (_, x) in cs.iter().rev() {
                    rename_walk_stmt(x, seen);
                }
            }
            Stmt::Label(_, x) => rename_walk_stmt(x, seen),
            Stmt::Case(_, x) | Stmt::Default(x) => rename_walk_stmt(x, seen),
            _ => {}
        }
    }
    let mut lit_assign: HashMap<String, String> = HashMap::new();
    let mut lit_defs: Vec<(String, GlobDef, bool)> = Vec::new();
    let mut literal_creation_order: Vec<String> = Vec::new();
    {
        let mut seen: Vec<String> = Vec::new();
        for (gname, d, _) in &user_defs {
            match d {
                GlobDef::Fun(FunDef::Internal(f)) => rename_walk_stmt(&f.body, &mut seen),
                GlobDef::Var(_) if matches!(init_exprs.get(gname), Some(Some(_))) => {
                    for e in init_exprs[gname].as_ref().unwrap() {
                        rename_walk_expr(e, &mut seen);
                    }
                }
                GlobDef::Var(v) => {
                    // C2C.convertInitList converts initializer items
                    // back-to-front (source-reversed), so strings in
                    // a global initializer register in that order
                    for i in v.init.iter().rev() {
                        if let InitData::AddrOf(n, _) = i {
                            if is_placeholder(n) && !seen.contains(n) {
                                seen.push(n.clone());
                            }
                        }
                    }
                }
                GlobDef::Fun(FunDef::External(..)) => {}
            }
        }
        // assign numbers in encounter order (shared counter)
        let mut assign: HashMap<String, String> = HashMap::new();
        for (k, ph) in seen.iter().enumerate() {
            assign.insert(ph.clone(), format!("__stringlit_{}", k + 1));
        }
        literal_creation_order = seen.iter().map(|ph| assign[ph].clone()).collect();
        lit_assign = assign.clone();
        fn rewrite_expr(e: &mut Expr, assign: &HashMap<String, String>) {
            match e {
                Expr::Var(n, _) => {
                    if let Some(r) = assign.get(n) {
                        *n = r.clone();
                    }
                }
                Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _)
                | Expr::AddrOf(a, _) | Expr::Cast(a, _) | Expr::UnOp(_, a, _)
                | Expr::PostIncr(_, a, _) => rewrite_expr(a, assign),
                Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _)
                | Expr::Assign(a, b, _) | Expr::Comma(a, b, _) => {
                    rewrite_expr(a, assign);
                    rewrite_expr(b, assign);
                }
                Expr::AssignOp(_, a, b, _, _) => {
                    rewrite_expr(a, assign);
                    rewrite_expr(b, assign);
                }
                Expr::Cond(a, b, c, _) => {
                    rewrite_expr(a, assign);
                    rewrite_expr(b, assign);
                    rewrite_expr(c, assign);
                }
                Expr::Call(f, args, _) => {
                    rewrite_expr(f, assign);
                    for a in args {
                        rewrite_expr(a, assign);
                    }
                }
                Expr::Builtin(_, _, args, _) => {
                    for a in args {
                        rewrite_expr(a, assign);
                    }
                }
                Expr::Paren(a, _, _) => rewrite_expr(a, assign),
                _ => {}
            }
        }
        fn rewrite_stmt(s: &mut Stmt, assign: &HashMap<String, String>) {
            match s {
                Stmt::Do(e) => rewrite_expr(e, assign),
                Stmt::Seq(a, b) => {
                    rewrite_stmt(a, assign);
                    rewrite_stmt(b, assign);
                }
                Stmt::If(e, a, b) => {
                    rewrite_expr(e, assign);
                    rewrite_stmt(a, assign);
                    rewrite_stmt(b, assign);
                }
                Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
                    rewrite_expr(e, assign);
                    rewrite_stmt(a, assign);
                }
                Stmt::For(a, e, b, c) => {
                    rewrite_stmt(a, assign);
                    rewrite_expr(e, assign);
                    rewrite_stmt(b, assign);
                    rewrite_stmt(c, assign);
                }
                Stmt::Return(Some(e)) => rewrite_expr(e, assign),
                Stmt::Switch(e, cs) => {
                    rewrite_expr(e, assign);
                    for (_, x) in cs {
                        rewrite_stmt(x, assign);
                    }
                }
                Stmt::Label(_, x) => rewrite_stmt(x, assign),
                Stmt::Case(_, x) | Stmt::Default(x) => rewrite_stmt(x, assign),
                _ => {}
            }
        }
        for (_, d, _) in &mut user_defs {
            match d {
                GlobDef::Fun(FunDef::Internal(f)) => {
                    let mut body = std::mem::replace(&mut f.body, Stmt::Skip);
                    rewrite_stmt(&mut body, &assign);
                    f.body = body;
                }
                GlobDef::Var(v) => {
                    for i in &mut v.init {
                        if let InitData::AddrOf(n, _) = i {
                            if let Some(r) = assign.get(n) {
                                *n = r.clone();
                            }
                        }
                    }
                }
                GlobDef::Fun(FunDef::External(..)) => {}
            }
        }
        // build the literal globals: narrow strings first (in fold
        // order), then wide ones (in assignment order)
        let str_by_ph: HashMap<String, Vec<u8>> = p
            .strings
            .iter()
            .map(|s| (s.name.clone(), s.bytes.clone()))
            .collect();
        let wstr_by_ph: HashMap<String, (Vec<u32>, lexer::CharKind)> =
            p.wstrings.iter().map(|(n, c, k)| (n.clone(), (c.clone(), *k))).collect();
        let mut narrow: Vec<(String, Vec<u8>)> = Vec::new();
        let mut wide: Vec<(String, (Vec<u32>, lexer::CharKind))> = Vec::new();
        for ph in &seen {
            if let Some(b) = str_by_ph.get(ph) {
                narrow.push((assign[ph].clone(), b.clone()));
            } else if let Some(c) = wstr_by_ph.get(ph) {
                wide.push((assign[ph].clone(), c.clone()));
            }
        }
        let creation: Vec<Vec<u8>> = narrow.iter().map(|(_, b)| b.clone()).collect();
        let fold_order = ocaml_hashtbl_fold_order(&creation);
        let mut narrow_by_content: HashMap<Vec<u8>, String> = narrow.iter().map(|(n, b)| (b.clone(), n.clone())).collect();
        let mut ordered_narrow: Vec<(String, Vec<u8>)> = Vec::new();
        for c in &fold_order {
            if let Some(n) = narrow_by_content.remove(c) {
                ordered_narrow.push((n, c.clone()));
            }
        }
        for (n, b) in narrow {
            if narrow_by_content.contains_key(&b) {
                ordered_narrow.push((n, b));
            }
        }
        for (name, bytes) in ordered_narrow {
            let mut init: Vec<InitData> = bytes
                .iter()
                .map(|b| InitData::I8(BigInt::from_i128(*b as i128)))
                .collect();
            init.push(InitData::I8(BigInt::zero()));
            lit_defs.push((
                name,
                GlobDef::Var(GlobVar {
                    ty: Type::Array(
                        Box::new(t_char()),
                        BigInt::from_i128(bytes.len() as i128 + 1),
                        Attr::none(),
                    ),
                    init,
                    readonly: true,
                    volatile: false,
                }),
                true,
            ));
        }
        // C2C.globals_for_strings: the wide literals in the fold
        // order of `wstringTable`, after the narrow ones
        let wkeys: Vec<(Vec<u32>, lexer::CharKind)> = wide.iter().map(|(_, k)| k.clone()).collect();
        let wfold = hashtbl_fold_order_by(&wkeys, |(c, k)| ocaml_hash_wkey(c, *k));
        let wide: Vec<(String, (Vec<u32>, lexer::CharKind))> = wfold
            .into_iter()
            .filter_map(|k| wide.iter().find(|(_, x)| *x == k).cloned())
            .collect();
        for (name, (codes, kind)) in wide {
            // C2C.global_for_wide_string: Init_int16 or Init_int32 items
            let item = |c: u32| match kind {
                lexer::CharKind::UShort => InitData::I16(BigInt::from_i128(c as i128)),
                _ => InitData::I32(BigInt::from_i128(c as i128)),
            };
            let mut init: Vec<InitData> = codes.iter().map(|c| item(*c)).collect();
            init.push(item(0));
            lit_defs.push((
                name,
                GlobDef::Var(GlobVar {
                    ty: Parser::wide_string_ty(codes.len(), kind),
                    init,
                    readonly: true,
                    volatile: false,
                }),
                true,
            ));
        }
    }
    let string_defs = lit_defs;

    // C2C.cleanupGlobals over `Env.initial_declarations() @ p` (C2C.ml
    // 1429-1474, 1526): a builtin redeclared by a file-scope (or block
    // `extern`) declaration that survives Cleanup shares the builtin's
    // identifier (Rename.reserve_builtins, enter_public); scanning from
    // the end, the user's declaration is kept and the builtin's initial
    // declaration dropped.
    let user_names: HashSet<String> = user_defs.iter().map(|(n, _, _)| n.clone()).collect();
    let builtin_globdefs: Vec<(String, GlobDef, bool)> = builtin_defs()
        .iter()
        .filter(|b| !user_names.contains(b.name))
        .map(|b| {
            let cc = builtin_cc(b.vararg, b.args.len());
            let ef = if b.external {
                ExtFun::External(b.name.to_string(), parser::signature_of(&b.args, &b.res, &cc))
            } else {
                ExtFun::Builtin(b.name.to_string(), parser::signature_of(&b.args, &b.res, &cc))
            };
            (
                b.name.to_string(),
                GlobDef::Fun(FunDef::External(ef, b.args.clone(), b.res.clone(), cc)),
                false,
            )
        })
        .collect();

    let helper_globdefs: Vec<(String, GlobDef, bool)> = helper_defs()
        .into_iter()
        .map(|(name, args, res)| {
            let cc = CallConv::default();
            let ef = ExtFun::Runtime(name.clone(), parser::signature_of(&args, &res, &cc));
            (name, GlobDef::Fun(FunDef::External(ef, args, res, cc)), false)
        })
        .collect();

    // defs order: helpers @ strings @ builtins @ users
    let mut all_defs: Vec<(String, GlobDef, bool)> = Vec::new();
    all_defs.extend(helper_globdefs.iter().cloned());
    all_defs.extend(string_defs.iter().cloned());
    all_defs.extend(builtin_globdefs.iter().cloned());
    let user_start = all_defs.len();
    all_defs.extend(std::mem::take(&mut user_defs));
    let user_defs = &all_defs[user_start..];

    // ---- interning (Camlcoq.intern_string order of C2C) ----
    fn intern_push(order: &mut Vec<String>, seen: &mut HashSet<String>, n: &str) {
        if seen.insert(n.to_string()) {
            order.push(n.to_string());
        }
    }
    fn intern_tags(order: &mut Vec<String>, seen: &mut HashSet<String>, t: &Type) {
        let mut ns = Vec::new();
        collect_type_names(t, &mut ns);
        for n in ns {
            intern_push(order, seen, &n);
        }
    }
    let mut order: Vec<String> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    for c in &types {
        intern_push(&mut order, &mut seen, &c.id.clone());
        for m in &c.members {
            // C2C's convertField interns the member name, then the
            // tags of the member's type.
            let (n, t) = match m {
                Member::Plain(n, t) => (n.clone(), Some(t.clone())),
                Member::Bitfield(n, ..) => (n.clone(), None),
            };
            intern_push(&mut order, &mut seen, &n);
            if let Some(t) = t {
                intern_tags(&mut order, &mut seen, &t);
            }
        }
    }
    for b in builtin_defs() {
        if !user_names.contains(b.name) {
            intern_push(&mut order, &mut seen, b.name);
        }
    }
    // `#pragma use_section C id...` interns each id when C2C reaches
    // the pragma among the globals (CPragmas.process_use_section_pragma)
    let pragma_ids: Vec<(usize, Vec<String>)> = p
        .pragmas
        .iter()
        .map(|(text, _, at)| {
            let t = pragma_tokens(text);
            let ids = if t.first().map(|x| x.as_str()) == Some("use_section") && t.len() >= 2 {
                t[2..].iter().filter(|x| *x != "," && *x != ";").cloned().collect()
            } else {
                Vec::new()
            };
            (*at, ids)
        })
        .collect();
    let mut first_index: HashMap<String, usize> = HashMap::new();
    for (i, g) in p.globals.iter().enumerate() {
        let n = parser::id_of(&g.name).and_then(|i| fin_all.get(i).cloned()).unwrap_or_else(|| g.name.clone());
        first_index.entry(n).or_insert(i);
    }
    let mut next_pragma = 0;
    for (name, g, _) in user_defs.iter() {
        let idx = first_index.get(name).copied().unwrap_or(usize::MAX);
        while next_pragma < pragma_ids.len() && pragma_ids[next_pragma].0 <= idx {
            for id in &pragma_ids[next_pragma].1 {
                intern_push(&mut order, &mut seen, id);
            }
            next_pragma += 1;
        }
        match g {
            // C2C.convertFundef: return type, then params (name, then
            // type), vars (same), body (convertStmt order), then the
            // function's own name.
            GlobDef::Fun(FunDef::Internal(f)) => {
                intern_tags(&mut order, &mut seen, &f.ret);
                for (n, t) in &f.params {
                    if !n.is_empty() {
                        intern_push(&mut order, &mut seen, n);
                    }
                    intern_tags(&mut order, &mut seen, t);
                }
                for (n, t) in &f.vars {
                    intern_push(&mut order, &mut seen, n);
                    intern_tags(&mut order, &mut seen, t);
                }
                let mut ns = Vec::new();
                intern_names_stmt(&f.body, &mut ns);
                for n in ns {
                    intern_push(&mut order, &mut seen, &n);
                }
                intern_push(&mut order, &mut seen, name);
            }
            // C2C.convertFundecl converts the function type first
            // (result type, then argument types right-to-left),
            // then interns the name.
            GlobDef::Fun(FunDef::External(_, args, res, _)) => {
                intern_tags(&mut order, &mut seen, res);
                for t in args.iter().rev() {
                    intern_tags(&mut order, &mut seen, t);
                }
                intern_push(&mut order, &mut seen, name);
            }
            // C2C.convertGlobvar interns the name, then converts the
            // type and the initializer.
            GlobDef::Var(v) if matches!(init_exprs.get(name), Some(Some(_))) => {
                intern_push(&mut order, &mut seen, name);
                intern_tags(&mut order, &mut seen, &v.ty);
                for e in init_exprs[name].as_ref().unwrap() {
                    let mut ns = Vec::new();
                    intern_names_expr(e, &mut ns);
                    for n in ns {
                        let n = lit_assign.get(&n).cloned().unwrap_or(n);
                        intern_push(&mut order, &mut seen, &n);
                    }
                }
            }
            GlobDef::Var(v) => {
                intern_push(&mut order, &mut seen, name);
                intern_tags(&mut order, &mut seen, &v.ty);
                for i in v.init.iter().rev() {
                    if let InitData::AddrOf(n, _) = i {
                        intern_push(&mut order, &mut seen, n);
                    }
                }
            }
        }
    }
    for (_, ids) in &pragma_ids[next_pragma..] {
        for id in ids {
            intern_push(&mut order, &mut seen, id);
        }
    }
    for (name, _, _) in &helper_globdefs {
        intern_push(&mut order, &mut seen, name);
    }
    intern_push(&mut order, &mut seen, "main");

    // names that appear in the printed program (ExportSexp.name_table)
    let mut name_set: HashSet<String> = HashSet::new();
    for (n, _, _) in &all_defs {
        name_set.insert(n.clone());
    }
    for c in &types {
        name_set.insert(c.id.clone());
        for m in &c.members {
            match m {
                Member::Plain(n, _) => {
                    name_set.insert(n.clone());
                }
                Member::Bitfield(n, ..) => {
                    name_set.insert(n.clone());
                }
            }
        }
    }
    name_set.insert("main".to_string());
    for (_, g, _) in user_defs.iter() {
        if let GlobDef::Fun(FunDef::Internal(f)) = g {
            for (n, _) in f.params.iter().chain(f.vars.iter()) {
                if !n.is_empty() {
                    name_set.insert(n.clone());
                }
            }
            let mut ns = Vec::new();
            collect_stmt_names(&f.body, &mut ns);
            for n in ns {
                name_set.insert(n);
            }
        }
    }

    let (atoms, first_unused): (HashMap<String, BigInt>, BigInt) = if opts.canonical_idents {
        let mut m = HashMap::new();
        for n in &name_set {
            m.insert(n.clone(), big::pos_of_string(n));
        }
        // atoms for any other name the printer may meet
        for n in &order {
            m.entry(n.clone())
                .or_insert_with(|| big::pos_of_string(n));
        }
        (m, BigInt::from_i128(128))
    } else {
        let mut m = HashMap::new();
        let mut next = 1i128;
        for n in &order {
            if name_set.contains(n) || true {
                m.insert(n.clone(), BigInt::from_i128(next));
                next += 1;
            }
        }
        (m, BigInt::from_i128(next))
    };

    let mut names: Vec<(BigInt, String)> = name_set
        .iter()
        .filter_map(|n| atoms.get(n).map(|a| (a.clone(), n.clone())))
        .collect();
    names.sort_by(|a, b| a.0.cmp(&b.0));

    // (`atom_is_static`, one entry per atom: a user global named like
    // a string literal's `__stringlit_N` is static, as the literal is)
    let static_names: HashSet<&String> =
        all_defs.iter().filter(|(_, _, is_static)| *is_static).map(|(n, _, _)| n).collect();
    let public: Vec<String> = all_defs
        .iter()
        .rev()
        .filter(|(n, _, _)| !static_names.contains(n))
        .map(|(n, _, _)| n.clone())
        .collect();

    let prog = Program {
        source: source.to_string(),
        first_unused,
        names,
        types,
        defs: all_defs.into_iter().map(|(n, g, _)| (n, g)).collect(),
        public,
        main: "main".to_string(),
    };
    Ok((prog, Ctx { atoms, canonical: opts.canonical_idents }))
}

// ---------- one input file ----------------------------------------------

/// `Tokenize.string` (cparser/Tokenize.mll): the words of a pragma.
fn pragma_tokens(s: &str) -> Vec<String> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    let start_c = |c: u8| c.is_ascii_alphanumeric() || c == b'$' || c == b'_';
    let cont_c = |c: u8| start_c(c) || c == b'-' || c == b'.';
    while i < b.len() {
        let c = b[i];
        if matches!(c, b' ' | b'\t' | b'\n' | b'\r') {
            i += 1;
        } else if c == b'"' {
            let mut buf = Vec::new();
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() && matches!(b[i + 1], b't' | b'n' | b'r' | b'\\' | b'"') {
                    buf.push(match b[i + 1] {
                        b't' => b'\t',
                        b'n' => b'\n',
                        b'r' => b'\r',
                        x => x,
                    });
                    i += 2;
                } else {
                    buf.push(b[i]);
                    i += 1;
                }
            }
            i += 1;
            out.push(String::from_utf8_lossy(&buf).into_owned());
        } else if c == b'\'' {
            let st = i + 1;
            i = st;
            while i < b.len() && b[i] != b'\'' {
                i += 1;
            }
            out.push(String::from_utf8_lossy(&b[st..i.min(b.len())]).into_owned());
            i += 1;
        } else if start_c(c) {
            let st = i;
            while i < b.len() && cont_c(b[i]) {
                i += 1;
            }
            out.push(s[st..i].to_string());
        } else {
            out.push((c as char).to_string());
            i += 1;
        }
    }
    out
}

/// C2C's processing of the top-level pragmas (`CPragmas.process_pragma`
/// of csyntax2sexp-lgpl): `section` defines a section, `use_section`
/// needs a known section and C identifiers, `reserve_register` is
/// rejected; any other pragma is ignored.  Sections do not appear in
/// the exported program; only the errors matter.
fn process_pragmas(pragmas: &[(String, u32, usize)], source: &str) -> Result<(), String> {
    let mut sections: std::collections::HashSet<String> =
        ["CODE", "DATA", "SDATA", "CONST", "SCONST", "STRING", "LITERAL", "JUMPTABLE"]
            .iter()
            .map(|x| x.to_string())
            .collect();
    let is_ident = |id: &str| {
        let b = id.as_bytes();
        !b.is_empty()
            && (b[0].is_ascii_alphabetic() || b[0] == b'_')
            && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
    };
    for (p, line, _) in pragmas {
        let err = |m: String| Err(format!("{}:{}: error: {}", source, line, m));
        let t = pragma_tokens(p);
        match t.first().map(|x| x.as_str()) {
            Some("section") => {
                if t.len() == 5 || t.len() == 6 {
                    sections.insert(t[1].clone());
                } else {
                    return err("ill-formed `section' pragma".into());
                }
            }
            Some("use_section") => {
                if t.len() < 2 {
                    return err("ill-formed `use_section' pragma".into());
                }
                for id in &t[2..] {
                    if id == "," || id == ";" {
                        continue;
                    }
                    if !is_ident(id) {
                        return err(format!("bad identifier `{}' in #pragma use_section", id));
                    }
                    if !sections.contains(&t[1]) {
                        return err(format!("unknown section name `{}'", t[1]));
                    }
                }
            }
            Some("reserve_register") => {
                return err("`reserve_register' pragma not supported by csyntax2sexp-lgpl".into());
            }
            _ => {}
        }
    }
    Ok(())
}

fn process_file(cli: &Cli, source: &str) -> Result<(), String> {
    if !std::path::Path::new(source).exists() {
        return Err(format!("no input file {}", source));
    }
    let is_c = source.ends_with(".c");
    // bytes, not text: sources need not be UTF-8 (ocamllex)
    let preprocessed_text: Vec<u8>;
    if is_c {
        if cli.preprocess_only {
            preprocess(cli, source, None)?;
            return Ok(());
        }
        preprocessed_text = if cli.dprepro {
            let base = match source.rfind('.') {
                Some(i) => &source[..i],
                None => source,
            };
            let dest = format!("{}.i", base);
            preprocess(cli, source, Some(&dest))?;
            std::fs::read(&dest).map_err(|e| format!("cannot read {}: {}", dest, e))?
        } else {
            preprocess_capture(cli, source)?
        };
    } else {
        preprocessed_text =
            std::fs::read(source).map_err(|e| format!("cannot read {}: {}", source, e))?;
    }

    let opts_rc = Rc::new(Options {
        canonical_idents: cli.opts.canonical_idents,
        malloc_may_fail: cli.opts.malloc_may_fail,
        native_calls: cli.opts.native_calls,
        flongdouble: cli.opts.flongdouble,
        fstruct_passing: cli.opts.fstruct_passing,
        fvararg_calls: cli.opts.fvararg_calls,
        funprototyped: cli.opts.funprototyped,
        funstructured_switch: cli.opts.funstructured_switch,
        fpacked_structs: cli.opts.fpacked_structs,
        finline_asm: cli.opts.finline_asm,
    });
    let mut no_rewrite: std::collections::HashSet<(usize, String)> = std::collections::HashSet::new();
    let mut seen: Vec<std::collections::BTreeSet<(usize, String)>> = Vec::new();
    loop {
    let mut rerun: Option<(Vec<(usize, String)>, Vec<(usize, String)>)> = None;
    let result = (|| -> Result<(), String> {
        let mut p = Parser::new(&preprocessed_text, source, opts_rc.clone())
            .map_err(|e| e.render())?;
        p.no_rewrite_ids = no_rewrite.clone();
        // the builtin environment (Env.set_builtins C2C.builtins);
        // Lexer.init_ctx: its typedef names
        p.tyctx.insert("__builtin_va_list".to_string());
        p.typedefs.insert(
            "__builtin_va_list".to_string(),
            Type::Array(
                Box::new(parser::t_long(Sign::Unsigned)),
                BigInt::from_i128(3),
                Attr::none(),
            ),
        );
        for b in builtin_defs() {
            // (`__builtin_debug` is not in Elab's environment: Unblock's)
            if b.external {
                continue;
            }
            let cc = builtin_cc(b.vararg, b.args.len());
            p.predeclared.insert(b.name.to_string());
            p.builtin_names.insert(b.name.to_string());
            p.global_types.insert(
                b.name.to_string(),
                (
                    Type::Fun(b.args.clone(), Box::new(b.res.clone()), cc),
                    Storage::Extern,
                ),
            );
        }
        for (name, args, res) in helper_defs() {
            p.predeclared.insert(name.clone());
            p.global_types.insert(
                name,
                (
                    Type::Fun(args, Box::new(res), CallConv::default()),
                    Storage::Extern,
                ),
            );
        }
        p.parse_program().map_err(|e| e.render())?;
        process_pragmas(&p.pragmas, source)?;
        let (prog, ctx) = match convert_program(&mut p, source, &cli.opts) {
            Err(e) if e == RERUN => {
                rerun = p.rerun_no_rewrite.take();
                return Ok(());
            }
            r => r?,
        };
        check_language_options(&prog, &cli.opts, source)?;
        // -malloc-may-fail is applied by the printer for EF_malloc decls:
        // rewrite here (ExportSexp.fundef / extfun behaviour).
        let mut prog = prog;
        if cli.opts.malloc_may_fail {
            rewrite_malloc(&mut prog);
        }
        // (printed as it is laid out: the text of a large program is
        // never held whole)
        let out = output_file(cli, source);
        let f = std::fs::File::create(&out).map_err(|e| format!("cannot write {}: {}", out, e))?;
        ast::print_program_to(&ctx, &prog, Box::new(std::io::BufWriter::with_capacity(1 << 20, f)))
            .map_err(|e| format!("cannot write {}: {}", out, e))?;
        Ok(())
    })();
    match rerun {
        Some((add, remove)) if result.is_ok() => {
            seen.push(no_rewrite.iter().cloned().collect());
            no_rewrite.extend(add);
            for k in &remove {
                no_rewrite.remove(k);
            }
            let next: std::collections::BTreeSet<(usize, String)> = no_rewrite.iter().cloned().collect();
            if seen.contains(&next) {
                return Err("internal error: C2C name rewrites do not converge".to_string());
            }
        }
        Some(_) => return Err("internal error: C2C name rewrites do not converge".to_string()),
        None => return result,
    }
    }
}

/// `convert_program` asks for a second elaboration (see
/// `Parser::no_rewrite_ids`).
const RERUN: &str = "\u{0}rerun";

/// C2C's "unsupported feature" errors of the language options that are
/// off (`-fno-struct-passing`, `-fno-vararg-calls`, `-fno-unprototyped`,
/// `-fnone`): checkFunctionType of every function type converted
/// (convertTyp, convertFundef), and the checks of a call (C2C.ml 1010-1021).
fn check_language_options(prog: &Program, opts: &parser::Options, source: &str) -> Result<(), String> {
    if opts.fstruct_passing && opts.fvararg_calls && opts.funprototyped {
        return Ok(());
    }
    let unsupported = |m: &str| format!("{}: error: unsupported feature: {}\n1 error detected.", source, m);
    let comp = |t: &Type| matches!(t, Type::Struct(..) | Type::Union(..));
    let sp_ret = "function returning a struct or union (consider adding option [-fstruct-passing])";
    let sp_arg = "function parameter of struct or union type (consider adding option [-fstruct-passing])";
    fn bad_fun(t: &Type, comp: &dyn Fn(&Type) -> bool) -> bool {
        match t {
            Type::Fun(ps, r, _) => comp(r) || ps.iter().any(|p| comp(p)) || bad_fun(r, comp) || ps.iter().any(|p| bad_fun(p, comp)),
            Type::Ptr(e, _) | Type::Array(e, _, _) => bad_fun(e, comp),
            _ => false,
        }
    }
    let check_ty = |t: &Type| -> Result<(), String> {
        if !opts.fstruct_passing && bad_fun(t, &comp) {
            return Err(unsupported(sp_ret));
        }
        Ok(())
    };
    fn exprs_of_stmt<'a>(s: &'a Stmt, out: &mut Vec<&'a Expr>) {
        match s {
            Stmt::Do(e) | Stmt::Return(Some(e)) => out.push(e),
            Stmt::Seq(a, b) => {
                exprs_of_stmt(a, out);
                exprs_of_stmt(b, out);
            }
            Stmt::If(e, a, b) => {
                out.push(e);
                exprs_of_stmt(a, out);
                exprs_of_stmt(b, out);
            }
            Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
                out.push(e);
                exprs_of_stmt(a, out);
            }
            Stmt::For(a, e, b, c) => {
                exprs_of_stmt(a, out);
                out.push(e);
                exprs_of_stmt(b, out);
                exprs_of_stmt(c, out);
            }
            Stmt::Switch(e, cs) => {
                out.push(e);
                for (_, b) in cs {
                    exprs_of_stmt(b, out);
                }
            }
            Stmt::Label(_, a) | Stmt::Case(_, a) | Stmt::Default(a) => exprs_of_stmt(a, out),
            _ => {}
        }
    }
    fn sub<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        match e {
            Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _) | Expr::AddrOf(a, _) | Expr::Cast(a, _)
            | Expr::UnOp(_, a, _) | Expr::PostIncr(_, a, _) | Expr::Paren(a, _, _) | Expr::Plus(a) => out.push(a),
            Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _) | Expr::Assign(a, b, _)
            | Expr::Comma(a, b, _) | Expr::AssignOp(_, a, b, _, _) => {
                out.push(a);
                out.push(b);
            }
            Expr::Cond(a, b, c, _) => {
                out.push(a);
                out.push(b);
                out.push(c);
            }
            Expr::Call(f, args, _) => {
                out.push(f);
                out.extend(args.iter());
            }
            Expr::Builtin(_, _, args, _) => out.extend(args.iter()),
            _ => {}
        }
    }
    for c in &prog.types {
        for m in &c.members {
            if let Member::Plain(_, t) = m {
                check_ty(t)?;
            }
        }
    }
    for (_, g) in &prog.defs {
        match g {
            GlobDef::Var(v) => check_ty(&v.ty)?,
            GlobDef::Fun(FunDef::External(_, args, res, _)) => {
                if !opts.fstruct_passing {
                    if comp(res) {
                        return Err(unsupported(sp_ret));
                    }
                    if args.iter().any(|t| comp(t)) {
                        return Err(unsupported(sp_arg));
                    }
                }
                for t in args.iter().chain(std::iter::once(res)) {
                    check_ty(t)?;
                }
            }
            GlobDef::Fun(FunDef::Internal(f)) => {
                if !opts.fstruct_passing {
                    if comp(&f.ret) {
                        return Err(unsupported(sp_ret));
                    }
                    if f.params.iter().any(|(_, t)| comp(t)) {
                        return Err(unsupported(sp_arg));
                    }
                }
                if f.cc.vararg.is_some() && !opts.fvararg_calls {
                    return Err(unsupported("variable-argument function (consider adding option [-fvararg-calls])"));
                }
                for (_, t) in f.params.iter().chain(f.vars.iter()) {
                    check_ty(t)?;
                }
                let mut work = Vec::new();
                exprs_of_stmt(&f.body, &mut work);
                while let Some(e) = work.pop() {
                    check_ty(&e.ty())?;
                    if let Expr::SizeOf(t, _) | Expr::AlignOf(t, _) = e {
                        check_ty(t)?;
                    }
                    if let Expr::Call(fe, args, rt) = e {
                        let ft = match fe.ty() {
                            Type::Ptr(t, _) => *t,
                            t => t,
                        };
                        if let Type::Fun(_, _, cc) = &ft {
                            if cc.unproto && !opts.funprototyped {
                                return Err(unsupported(
                                    "call to unprototyped function (consider adding option [-funprototyped])",
                                ));
                            }
                            if cc.vararg.is_some() && !opts.fvararg_calls {
                                return Err(unsupported(
                                    "call to variable-argument function (consider adding option [-fvararg-calls])",
                                ));
                            }
                        }
                        if !opts.fstruct_passing {
                            if comp(rt) {
                                return Err(unsupported(sp_ret));
                            }
                            if args.iter().any(|a| comp(&a.ty())) {
                                return Err(unsupported(sp_arg));
                            }
                        }
                    }
                    sub(e, &mut work);
                }
            }
        }
    }
    Ok(())
}

fn rewrite_malloc(prog: &mut Program) {
    for (_, g) in prog.defs.iter_mut() {
        if let GlobDef::Fun(FunDef::External(ef, args, res, cc)) = g {
            if matches!(ef, ExtFun::Malloc) {
                let sg = parser::signature_of(args, res, cc);
                *ef = ExtFun::External("malloc".to_string(), sg);
            }
        }
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cli = parse_cli(&args).map_err(|e| e)?;
    if cli.output.is_some() && cli.inputs.len() >= 2 {
        return Err("Ambiguous '-o' option (multiple source files)".to_string());
    }
    if cli.inputs.is_empty() {
        return Err("no input file".to_string());
    }
    for f in &cli.inputs {
        process_file(&cli, f)?;
    }
    Ok(())
}

/// The stack of the thread doing the work: the parser, the elaborator
/// and the walkers are recursive (nesting depth, statement lists, long
/// expression chains), like the reference's OCaml code; a large stack,
/// reserved but committed only as used, bounds them far beyond real code.
const WORK_STACK: usize = 4 << 30;

fn main() -> ExitCode {
    // (under a virtual-memory limit the reservation can fail: smaller
    // stacks then, down to the reference's 8 MB)
    let mut spawned = Err(String::new());
    for size in [WORK_STACK, WORK_STACK / 4, WORK_STACK / 16, WORK_STACK / 64, 8 << 20] {
        match std::thread::Builder::new().stack_size(size).spawn(run) {
            Ok(h) => {
                spawned = Ok(h);
                break;
            }
            Err(e) => spawned = Err(format!("cannot start the exporter thread: {}", e)),
        }
    }
    let r = spawned.and_then(|h| h.join().unwrap_or_else(|_| Err("internal error".to_string())));
    match r {
        Ok(()) => ExitCode::from(0),
        Err(e) => {
            if e.contains(": error:") && !e.contains("detected") {
                eprintln!("{}\n1 error detected.", e);
            } else {
                eprintln!("{}", e);
            }
            let _ = std::io::stderr().flush();
            ExitCode::from(2)
        }
    }
}

