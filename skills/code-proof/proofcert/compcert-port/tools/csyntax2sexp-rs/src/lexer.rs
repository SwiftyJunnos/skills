// SPDX-License-Identifier: LGPL-2.1-or-later
// Copyright (c) Institut National de Recherche en Informatique et en Automatique
// (INRIA): the CompCert 3.17 sources this file is ported from.
// Copyright (c) 2026 Meta Platforms, Inc. and affiliates: the Rust port.
//
// MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file is a Rust port
// of `cparser/Lexer.mll` of CompCert 3.17, written for csyntax2sexp-rs and
// changed since 2026-11-23 (the date of each change: the version history of
// the development repository). It is distributed solely under
// LGPL-2.1-or-later (the GNU Lesser General Public License, version 2.1 or, at
// your option, any later version); the INRIA Non-Commercial License Agreement
// named in CompCert's original notices does not apply.

//! Lexer for preprocessed C (the output of `gcc -E`, or a `.i` file given
//! directly).  Port of the token classes of `cparser/Lexer.mll` (LGPL):
//! identifiers, integer/floating/character constants, string literals and
//! punctuators; `# <n> "file"` line markers are tracked for diagnostics.

use crate::big::BigInt;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum FloatKind {
    Single,
    Double,
    LongDouble,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Int(BigInt, IntSuffix),
    Float(f64, FloatKind),
    /// A character constant: its value and type (Elab.elab_constant).
    Char(BigInt, CharKind),
    /// A narrow string literal (plain or `u8`), after concatenation.
    Str(Vec<u8>),
    /// A wide string literal (`L`, `u`, `U`), after concatenation.
    WideStr(Vec<u32>, CharKind),
    /// A string literal as lexed (`Lexer.string_literal`), before the
    /// concatenation of adjacent literals.
    StrLit(Enc, Vec<i64>),
    Punct(&'static str),
    /// A `#pragma` line (Lexer.mll's `hash` rule): the text after
    /// `pragma` and its whitespace.
    Pragma(String),
    /// A string literal that Elab rejects (`check_char_range`): the
    /// error is reported only if the literal is elaborated (an excess
    /// initializer element is not).
    BadStr(String),
    Eof,
}

/// `Cabs.encoding`: the prefix of a character or string literal.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Enc {
    None,
    Wide,
    U16,
    U32,
    Utf8,
}

/// The integer kind of a character constant (`int`, `char16_t` =
/// `unsigned short`, `char32_t` = `unsigned int`; `wchar_t` is `int`)
/// or of the elements of a wide string literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CharKind {
    Int,
    UShort,
    UInt,
}

impl Enc {
    /// `Elab.ikind_of_encoding` for wide encodings.
    fn wide_kind(self) -> CharKind {
        match self {
            Enc::U16 => CharKind::UShort,
            Enc::U32 => CharKind::UInt,
            _ => CharKind::Int,
        }
    }
}

/// `Lexer.chr`: a character of a literal, either a source character
/// (a Unicode code point, encoded according to the literal) or an
/// escape (a raw value, never encoded).
enum Chr {
    Chr(u32),
    Esc(i64),
}

/// `Lexer.add_char`.
fn add_char(enc: Enc, c: Chr, accu: &mut Vec<i64>) {
    match (c, enc) {
        (Chr::Esc(x), _) => accu.push(x),
        (Chr::Chr(x), Enc::None | Enc::Utf8) => {
            let x = x as i64;
            if x <= 0x7F {
                accu.push(x);
            } else if x <= 0x7FF {
                accu.extend([0xC0 | (x >> 6), 0x80 | (x & 0x3F)]);
            } else if x <= 0xFFFF {
                accu.extend([0xE0 | (x >> 12), 0x80 | ((x >> 6) & 0x3F), 0x80 | (x & 0x3F)]);
            } else {
                accu.extend([
                    0xF0 | (x >> 18),
                    0x80 | ((x >> 12) & 0x3F),
                    0x80 | ((x >> 6) & 0x3F),
                    0x80 | (x & 0x3F),
                ]);
            }
        }
        (Chr::Chr(x), Enc::U16) => {
            let x = x as i64;
            if x <= 0xFFFF {
                accu.push(x);
            } else {
                let x = x - 0x10000;
                accu.extend([0xD800 | (x >> 10), 0xDC00 | (x & 0x3FF)]);
            }
        }
        // `wchar_t` is 4 bytes on x86-64 Linux: not encoded
        (Chr::Chr(x), Enc::U32 | Enc::Wide) => accu.push(x as i64),
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct IntSuffix {
    pub unsigned: bool,
    pub long: bool,
    pub llong: bool,
    pub hex: bool, // hex or octal literal (C99 non-decimal type selection)
}

#[derive(Clone, Debug)]
pub struct LexError {
    pub msg: String,
    pub line: u32,
}

pub struct Lexer {
    b: Vec<u8>,
    i: usize,
    pub line: u32,
    pub file: String,
    /// At the beginning of a line (Lexer.mll's `initial_linebegin`):
    /// only there does `#` start a directive.
    bol: bool,
    pending_pragma: Option<String>,
}

impl Lexer {
    /// The source is bytes, as for ocamllex: no UTF-8 requirement
    /// outside the decoding of literals (Lexer.mll's `char`).
    pub fn new(text: &[u8], file: &str) -> Self {
        Lexer { b: text.to_vec(), i: 0, line: 1, file: file.to_string(), bol: true, pending_pragma: None }
    }

    fn err(&self, msg: &str) -> LexError {
        LexError { msg: msg.to_string(), line: self.line }
    }

    fn skip_ws_and_comments(&mut self) -> Result<(), LexError> {
        loop {
            // Lexer.mll: `whitespace_char_no_newline` and '\n'
            while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | 0x0B | 0x0C | b'\r' | b'\n') {
                if self.b[self.i] == b'\n' {
                    self.line += 1;
                    self.bol = true;
                }
                self.i += 1;
            }
            if self.i + 1 < self.b.len() && self.b[self.i] == b'/' && self.b[self.i + 1] == b'*' {
                self.i += 2;
                while self.i + 1 < self.b.len()
                    && !(self.b[self.i] == b'*' && self.b[self.i + 1] == b'/')
                {
                    if self.b[self.i] == b'\n' {
                        self.line += 1;
                    }
                    self.i += 1;
                }
                if self.i + 1 >= self.b.len() {
                    return Err(self.err("unterminated comment"));
                }
                self.i += 2;
                self.bol = false;
                continue;
            }
            if self.i + 1 < self.b.len() && self.b[self.i] == b'/' && self.b[self.i + 1] == b'/' {
                while self.i < self.b.len() && self.b[self.i] != b'\n' {
                    self.i += 1;
                }
                continue;
            }
            // line markers / pragmas at line start (after whitespace handled,
            // a '#' here is a directive because code cannot start with '#')
            if self.i < self.b.len() && self.b[self.i] == b'#' && self.bol {
                // read to end of line
                let start = self.i;
                while self.i < self.b.len() && self.b[self.i] != b'\n' {
                    self.i += 1;
                }
                let text = String::from_utf8_lossy(&self.b[start..self.i]).to_string();
                // `whitespace* "pragma" whitespace+ (rest) '\n'`
                {
                    let ws = |c: char| matches!(c, ' ' | '\t' | '\x0b' | '\x0c' | '\r');
                    let after = text[1..].trim_start_matches(ws);
                    if let Some(rest) = after.strip_prefix("pragma") {
                        if rest.starts_with(ws) && self.i < self.b.len() {
                            self.pending_pragma = Some(rest.trim_start_matches(ws).to_string());
                            break;
                        }
                    }
                }
                if self.i >= self.b.len() {
                    return Err(self.err("unexpected end of file"));
                }
                let t = text.trim_start_matches('#').trim();
                let mut parts = t.splitn(2, char::is_whitespace);
                if let Some(num) = parts.next() {
                    if num.chars().all(|c| c.is_ascii_digit()) && !num.is_empty() {
                        if let Ok(n) = num.parse::<u32>() {
                            self.line = n.saturating_sub(1); // newline below bumps
                            if let Some(rest) = parts.next() {
                                let rest = rest.trim();
                                if rest.starts_with('"') {
                                    if let Some(end) = rest[1..].find('"') {
                                        self.file = rest[1..1 + end].to_string();
                                    }
                                }
                            }
                        }
                    }
                }
                continue;
            }
            break;
        }
        Ok(())
    }

    pub fn next(&mut self) -> Result<Tok, LexError> {
        self.skip_ws_and_comments()?;
        if let Some(p) = self.pending_pragma.take() {
            return Ok(Tok::Pragma(p));
        }
        if self.i >= self.b.len() {
            return Ok(Tok::Eof);
        }
        self.bol = false;
        let c = self.b[self.i];
        // identifiers / keywords
        // encoding prefixes of literals (Lexer.mll: `(""|"L"|"u"|"U") "'"`,
        // `(""|"L"|"u"|"U"|"u8") "\""`)
        {
            let at = |k: usize| self.b.get(self.i + k).copied();
            let pre = match (c, at(1), at(2)) {
                (b'L', Some(b'\'' | b'"'), _) => Some((Enc::Wide, 1)),
                (b'u', Some(b'\'' | b'"'), _) => Some((Enc::U16, 1)),
                (b'U', Some(b'\'' | b'"'), _) => Some((Enc::U32, 1)),
                (b'u', Some(b'8'), Some(b'"')) => Some((Enc::Utf8, 2)),
                _ => None,
            };
            if let Some((enc, n)) = pre {
                self.i += n;
                return self.lex_string_or_char(enc);
            }
        }
        // Lexer.mll `identifier`: ASCII letters, digits, '_' and '$'
        if c.is_ascii_alphabetic() || c == b'_' || c == b'$' {
            let start = self.i;
            while self.i < self.b.len() {
                let d = self.b[self.i];
                if d.is_ascii_alphanumeric() || d == b'_' || d == b'$' {
                    self.i += 1;
                } else {
                    break;
                }
            }
            let id = String::from_utf8_lossy(&self.b[start..self.i]).into_owned();
            // `__extension__` is an ignored keyword; `_Complex` and
            // `_Imaginary` are reserved (fatal)
            if id == "__extension__" {
                return self.next();
            }
            if id == "_Complex" || id == "_Imaginary" {
                return Err(self.err(&format!("illegal use of reserved keyword `{}'", id)));
            }
            return Ok(Tok::Ident(id));
        }
        if c.is_ascii_digit()
            || (c == b'.' && self.i + 1 < self.b.len() && self.b[self.i + 1].is_ascii_digit())
        {
            return self.lex_number();
        }
        if c == b'"' || c == b'\'' {
            return self.lex_string_or_char(Enc::None);
        }
        // punctuators, longest first
        const PUNCTS: &[&str] = &[
            "...", ">>=", "<<=", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&",
            "||", "*=", "/=", "%=", "+=", "-=", "&=", "^=", "|=", "<%", "%>", "<:", ":>",
        ];
        let rest = &self.b[self.i..];
        for p in PUNCTS {
            if rest.starts_with(p.as_bytes()) {
                self.i += p.len();
                return Ok(Tok::Punct(match *p {
                    "..." => "...",
                    ">>=" => ">>=",
                    "<<=" => "<<=",
                    "->" => "->",
                    "++" => "++",
                    "--" => "--",
                    "<<" => "<<",
                    ">>" => ">>",
                    "<=" => "<=",
                    ">=" => ">=",
                    "==" => "==",
                    "!=" => "!=",
                    "&&" => "&&",
                    "||" => "||",
                    "*=" => "*=",
                    "/=" => "/=",
                    "%=" => "%=",
                    "+=" => "+=",
                    "-=" => "-=",
                    "&=" => "&=",
                    "^=" => "^=",
                    "|=" => "|=",
                    // digraphs
                    "<%" => "{",
                    "%>" => "}",
                    "<:" => "[",
                    ":>" => "]",
                    _ => unreachable!(),
                }));
            }
        }
        let single: &'static str = match c {
            b'[' => "[",
            b']' => "]",
            b'(' => "(",
            b')' => ")",
            b'{' => "{",
            b'}' => "}",
            b'.' => ".",
            b'&' => "&",
            b'*' => "*",
            b'+' => "+",
            b'-' => "-",
            b'~' => "~",
            b'!' => "!",
            b'/' => "/",
            b'%' => "%",
            b'<' => "<",
            b'>' => ">",
            b'^' => "^",
            b'|' => "|",
            b'?' => "?",
            b':' => ":",
            b';' => ";",
            b'=' => "=",
            b',' => ",",
            _ => return Err(self.err(&format!("invalid symbol '\\x{:02x}'", c))),
        };
        self.i += 1;
        Ok(Tok::Punct(single))
    }

    /// `Lexer.char`: one character of a literal (`self.i` on it).
    fn lex_char(&mut self) -> Result<Chr, LexError> {
        let b = &self.b;
        let i = self.i;
        let hex = |k: usize| b.get(k).map_or(false, |c| c.is_ascii_hexdigit());
        if b[i] == b'\\' {
            let c = b.get(i + 1).copied().unwrap_or(0);
            // universal character names: exactly 4 or 8 hex digits
            for (pfx, n) in [(b'u', 4usize), (b'U', 8)] {
                if c == pfx && (0..n).all(|k| hex(i + 2 + k)) {
                    let txt = std::str::from_utf8(&b[i + 2..i + 2 + n]).unwrap();
                    let x = u32::from_str_radix(txt, 16).unwrap();
                    self.i = i + 2 + n;
                    if x > 0x10FFFF || (0xD800..=0xDFFF).contains(&x) || (x < 0xA0 && x != 0x24 && x != 0x40 && x != 0x60) {
                        return Err(self.err(&format!("Wrong universal character name U+{:X}", x)));
                    }
                    return Ok(Chr::Chr(x));
                }
            }
            if c == b'x' && hex(i + 2) {
                let mut j = i + 2;
                while hex(j) {
                    j += 1;
                }
                let txt = std::str::from_utf8(&b[i + 2..j]).unwrap().trim_start_matches('0');
                self.i = j;
                // Int64.of_string "0x..": at most 64 bits, wrapping
                if txt.len() > 16 {
                    return Err(self.err("overflow in hexadecimal escape sequence"));
                }
                let v = if txt.is_empty() { 0 } else { u64::from_str_radix(txt, 16).unwrap() };
                return Ok(Chr::Esc(v as i64));
            }
            if (b'0'..=b'7').contains(&c) {
                let mut j = i + 1;
                let mut v = 0i64;
                while j < i + 4 && j < b.len() && (b'0'..=b'7').contains(&b[j]) {
                    v = v * 8 + (b[j] - b'0') as i64;
                    j += 1;
                }
                self.i = j;
                return Ok(Chr::Esc(v));
            }
            let v = match c {
                b'\'' | b'"' | b'?' | b'\\' => c as i64,
                b'a' => 7,
                b'b' => 8,
                b'e' => 27,
                b'f' => 12,
                b'n' => 10,
                b'r' => 13,
                b't' => 9,
                b'v' => 11,
                b'u' | b'U' => return Err(self.err("incomplete universal character name")),
                _ => return Err(self.err(&format!("incorrect escape sequence '\\{}'", c as char))),
            };
            self.i = i + 2;
            return Ok(Chr::Esc(v));
        }
        // source characters, decoded from UTF-8 (an invalid byte is
        // kept as is)
        let c1 = b[i];
        let cont = |k: usize| b.get(i + k).map_or(false, |c| (0x80..=0xBF).contains(c));
        let (x, n) = match c1 {
            0x00..=0x7F => (c1 as u32, 1),
            0xC0..=0xDF if cont(1) => (((c1 as u32 & 0x1F) << 6) | (b[i + 1] as u32 & 0x3F), 2),
            0xE0..=0xEF if cont(1) && cont(2) => (
                ((c1 as u32 & 0x0F) << 12) | ((b[i + 1] as u32 & 0x3F) << 6) | (b[i + 2] as u32 & 0x3F),
                3,
            ),
            0xF0..=0xF7 if cont(1) && cont(2) && cont(3) => (
                ((c1 as u32 & 0x07) << 18)
                    | ((b[i + 1] as u32 & 0x3F) << 12)
                    | ((b[i + 2] as u32 & 0x3F) << 6)
                    | (b[i + 3] as u32 & 0x3F),
                4,
            ),
            _ => {
                self.i = i + 1;
                return Ok(Chr::Esc(c1 as i64));
            }
        };
        self.i = i + n;
        Ok(Chr::Chr(x))
    }

    /// `Lexer.char_literal` / `Lexer.string_literal`, then, for a
    /// character constant, `Elab.elab_char_constant` (Elab.ml 412) and
    /// the kind of `Elab.elab_constant`.
    fn lex_string_or_char(&mut self, enc: Enc) -> Result<Tok, LexError> {
        let quote = self.b[self.i];
        self.i += 1;
        let mut accu: Vec<i64> = Vec::new();
        loop {
            match self.b.get(self.i) {
                None | Some(b'\n') => {
                    return Err(self.err(if quote == b'"' {
                        "missing terminating '\"' character"
                    } else {
                        "missing terminating \"'\" character"
                    }))
                }
                Some(&c) if c == quote => {
                    self.i += 1;
                    break;
                }
                // a backslash-newline is removed by the preprocessor
                Some(b'\\') if self.b.get(self.i + 1) == Some(&b'\n') => {
                    self.i += 2;
                    self.line += 1;
                }
                Some(_) => {
                    let c = self.lex_char()?;
                    add_char(if quote == b'"' { enc } else { Enc::U32 }, c, &mut accu);
                }
            }
        }
        if quote == b'"' {
            return Ok(Tok::StrLit(enc, accu));
        }
        // character constant
        if enc == Enc::Utf8 {
            return Err(self.err("u8 character constants are not supported"));
        }
        let len = accu.len();
        let v: i64 = match (len, enc) {
            (0, _) => return Err(self.err("empty character constant")),
            (1, _) => accu[0],
            (_, Enc::None) => {
                if len > 4 {
                    return Err(self.err(&format!(
                        "{}-character constant too long, overflows its type",
                        len
                    )));
                }
                if let Some(c) = accu.iter().find(|c| **c >= 256) {
                    return Err(self.err(&format!("escape sequence 0x{:X} is out of range", c)));
                }
                accu.iter().fold(0i64, |a, d| (a << 8).wrapping_add(*d))
            }
            _ => return Err(self.err(&format!("{}-character constant not supported", len))),
        };
        // Ceval.normalize_int to the kind of the encoding (a single
        // plain character is a `char`, signed on x86)
        let v = match enc {
            Enc::None if len == 1 => v as i8 as i64,
            Enc::None => v as i32 as i64,
            Enc::U16 => v as u16 as i64,
            Enc::U32 => v as u32 as i64,
            _ => v as i32 as i64,
        };
        let kind = if enc == Enc::None { CharKind::Int } else { enc.wide_kind() };
        Ok(Tok::Char(BigInt::from_i128(v as i128), kind))
    }

    /// Lexer.mll's number rules: the longest match among
    /// `integer_constant`, `decimal_floating_constant`,
    /// `hexadecimal_floating_constant` and `preprocessing_number` (ties
    /// go to the earlier rule); a preprocessing number longer than every
    /// constant is an error ("invalid numerical constant").  The value
    /// and type checks are Elab's `elab_int_constant`; floats are
    /// converted once, correctly rounded, as C2C's `convertFloat`
    /// (`Float.from_parsed` / `Float32.from_parsed`).
    fn lex_number(&mut self) -> Result<Tok, LexError> {
        let s = self.i;
        let n = self.b.len();
        let b = &self.b;
        let at = |k: usize| -> u8 { if k < n { b[k] } else { 0 } };
        let digits = |mut k: usize, f: fn(&u8) -> bool| {
            while f(&at(k)) {
                k += 1;
            }
            k
        };
        let exp_part = |k: usize, m1: u8, m2: u8| {
            if at(k) == m1 || at(k) == m2 {
                let mut j = k + 1;
                if matches!(at(j), b'+' | b'-') {
                    j += 1;
                }
                let d = digits(j, u8::is_ascii_digit);
                if d > j {
                    return d;
                }
            }
            k
        };
        // preprocessing_number
        let mut pp = s;
        if at(pp) == b'.' {
            pp += 1;
        }
        pp += 1;
        loop {
            let c = at(pp);
            if matches!(c, b'e' | b'E' | b'p' | b'P') && matches!(at(pp + 1), b'+' | b'-') {
                pp += 2;
            } else if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' {
                pp += 1;
            } else {
                break;
            }
        }
        let hexp = at(s) == b'0' && matches!(at(s + 1), b'x' | b'X');
        // integer_constant
        let int_end = if hexp && at(s + 2).is_ascii_hexdigit() {
            Some(digits(s + 2, u8::is_ascii_hexdigit))
        } else if at(s) == b'0' {
            Some(digits(s + 1, |c| (b'0'..=b'7').contains(c)))
        } else if at(s).is_ascii_digit() {
            Some(digits(s + 1, u8::is_ascii_digit))
        } else {
            None
        };
        let int_len = int_end.map(|e| {
            let u = |k: usize| matches!(at(k), b'u' | b'U');
            let l = |k: usize| matches!(at(k), b'l' | b'L');
            let ll = |k: usize| (at(k) == b'l' && at(k + 1) == b'l') || (at(k) == b'L' && at(k + 1) == b'L');
            if (u(e) && ll(e + 1)) || (ll(e) && u(e + 2)) {
                e + 3
            } else if (u(e) && l(e + 1)) || (l(e) && u(e + 1)) || ll(e) {
                e + 2
            } else if u(e) || l(e) {
                e + 1
            } else {
                e
            }
        });
        // decimal_floating_constant
        let dec_len = {
            let ie = digits(s, u8::is_ascii_digit);
            let (ok, k) = if at(ie) == b'.' {
                let fe = digits(ie + 1, u8::is_ascii_digit);
                let ok = ie > s || fe > ie + 1;
                (ok, if ok { exp_part(fe, b'e', b'E') } else { fe })
            } else {
                let k = exp_part(ie, b'e', b'E');
                (ie > s && k > ie, k)
            };
            if ok {
                Some(if matches!(at(k), b'f' | b'F' | b'l' | b'L') { k + 1 } else { k })
            } else {
                None
            }
        };
        // hexadecimal_floating_constant
        let hex_len = if hexp {
            let j = s + 2;
            let ie = digits(j, u8::is_ascii_hexdigit);
            let (ok, k) = if at(ie) == b'.' {
                let fe = digits(ie + 1, u8::is_ascii_hexdigit);
                (ie > j || fe > ie + 1, fe)
            } else {
                (ie > j, ie)
            };
            let k2 = exp_part(k, b'p', b'P');
            if ok && k2 > k {
                Some(if matches!(at(k2), b'f' | b'F' | b'l' | b'L') { k2 + 1 } else { k2 })
            } else {
                None
            }
        } else {
            None
        };
        let mut best: Option<(usize, u8)> = None;
        for (len, which) in [(int_len, 0u8), (dec_len, 1), (hex_len, 2)] {
            if let Some(len) = len {
                if best.map_or(true, |(bl, _)| len > bl) {
                    best = Some((len, which));
                }
            }
        }
        let text = String::from_utf8_lossy(&b[s..pp]).into_owned();
        let (end, which) = match best {
            Some((e, w)) if e == pp => (e, w),
            _ => {
                self.i = pp;
                return Err(self.err(&format!(
                    "invalid numerical constant '{}' These characters form a preprocessor number, but not a constant",
                    text
                )));
            }
        };
        self.i = end;
        let kind_of = |t: &str| match t.as_bytes().last() {
            Some(b'f' | b'F') => FloatKind::Single,
            Some(b'l' | b'L') => FloatKind::LongDouble,
            _ => FloatKind::Double,
        };
        match which {
            0 => {
                let up = text.to_ascii_uppercase();
                let (body, unsigned, long, llong) = if up.ends_with("ULL") || up.ends_with("LLU") {
                    (&up[..up.len() - 3], true, false, true)
                } else if up.ends_with("LL") {
                    (&up[..up.len() - 2], false, false, true)
                } else if up.ends_with("UL") || up.ends_with("LU") {
                    (&up[..up.len() - 2], true, true, false)
                } else if up.ends_with('L') {
                    (&up[..up.len() - 1], false, true, false)
                } else if up.ends_with('U') {
                    (&up[..up.len() - 1], true, false, false)
                } else {
                    (&up[..], false, false, false)
                };
                let (digs, base) = if let Some(d) = body.strip_prefix("0X") {
                    (d, 16)
                } else if let Some(d) = body.strip_prefix('0') {
                    (d, 8)
                } else {
                    (body, 10)
                };
                let mut v: u128 = 0;
                for ch in digs.bytes() {
                    v = v * base + (ch as char).to_digit(16).unwrap() as u128;
                    if v > u64::MAX as u128 {
                        return Err(self.err(&format!(
                            "integer literal '{}' is too large to be represented in any integer type",
                            text
                        )));
                    }
                }
                let suf = IntSuffix { unsigned, long, llong, hex: base != 10 };
                let v = BigInt::from_u128(v);
                if int_kind(&v, &suf).is_none() {
                    return Err(self.err(&format!(
                        "integer literal '{}' is too large to be represented in a signed integer type",
                        text
                    )));
                }
                Ok(Tok::Int(v, suf))
            }
            1 => {
                let kind = kind_of(&text);
                let body = if kind == FloatKind::Double { &text[..] } else { &text[..text.len() - 1] };
                let v = if kind == FloatKind::Single {
                    body.parse::<f32>().map(|x| x as f64)
                } else {
                    body.parse::<f64>()
                };
                v.map(|v| Tok::Float(v, kind)).map_err(|_| self.err("bad floating constant"))
            }
            _ => {
                let kind = kind_of(&text);
                let body = if kind == FloatKind::Double { &text[2..] } else { &text[2..text.len() - 1] };
                let pi = body.find(['p', 'P']).unwrap();
                let (mant, exp) = (&body[..pi], &body[pi + 1..]);
                let (ip, fp) = match mant.find('.') {
                    Some(k) => (&mant[..k], &mant[k + 1..]),
                    None => (mant, ""),
                };
                Ok(Tok::Float(hex_float_value(ip, fp, exp, kind == FloatKind::Single), kind))
            }
        }
    }

    pub fn tokenize_all(&mut self) -> Result<Vec<(Tok, u32, String)>, LexError> {
        let mut raw = Vec::new();
        loop {
            let line = self.line;
            let file = self.file.clone();
            let t = self.next()?;
            let eof = t == Tok::Eof;
            raw.push((t, line, file));
            if eof {
                break;
            }
        }
        // Lexer.mll (the token loop, `doConcat`): consecutive string
        // literals are merged, then checked and converted as in
        // `Elab.elab_string_literal` (Elab.ml 446)
        let mut out = Vec::with_capacity(raw.len());
        let mut k = 0;
        while k < raw.len() {
            let (line, file) = match &raw[k] {
                (Tok::StrLit(..), line, file) => (*line, file.clone()),
                _ => {
                    out.push(raw[k].clone());
                    k += 1;
                    continue;
                }
            };
            let mut j = k;
            while matches!(raw.get(j), Some((Tok::StrLit(..), _, _))) {
                j += 1;
            }
            let (enc, chars) = Self::concat(&raw[k..j], line)?;
            let tok = match Self::string_token(enc, chars) {
                Ok(t) => t,
                Err(m) => Tok::BadStr(m),
            };
            out.push((tok, line, file));
            k = j;
        }
        Ok(out)
    }

    /// `doConcat`: right to left; an empty right part keeps the
    /// encoding of the left one.
    fn concat(toks: &[(Tok, u32, String)], line: u32) -> Result<(Enc, Vec<i64>), LexError> {
        let (enc, s) = match &toks[0].0 {
            Tok::StrLit(e, s) => (*e, s.clone()),
            _ => unreachable!(),
        };
        if toks.len() == 1 {
            return Ok((enc, s));
        }
        let (enc2, s2) = Self::concat(&toks[1..], line)?;
        if s2.is_empty() {
            return Ok((enc, s));
        }
        let e = if enc == Enc::None {
            enc2
        } else if enc2 == Enc::None || enc == enc2 {
            enc
        } else {
            return Err(LexError {
                msg: "unsupported non-standard concatenation of string literals".into(),
                line,
            });
        };
        let mut s = s;
        s.extend(s2);
        Ok((e, s))
    }

    /// `Elab.elab_string_literal`: the range check of the characters
    /// (`check_char_range`) and the literal.
    fn string_token(enc: Enc, chars: Vec<i64>) -> Result<Tok, String> {
        let bytes = match enc {
            Enc::None | Enc::Utf8 => 1,
            Enc::U16 => 2,
            Enc::Wide | Enc::U32 => 4,
        };
        let max: i64 = 1i64 << (8 * bytes);
        if let Some(c) = chars.iter().find(|c| **c >= max) {
            return Err(format!("escape sequence 0x{:X} is out of range", c));
        }
        Ok(match enc {
            Enc::None | Enc::Utf8 => Tok::Str(chars.iter().map(|c| *c as u8).collect()),
            _ => Tok::WideStr(chars.iter().map(|c| *c as u32).collect(), enc.wide_kind()),
        })
    }
}

/// The C integer kinds Elab tries for a literal (`elab_int_constant`),
/// in order: 0 int, 1 unsigned int, 2 long, 3 unsigned long, 4 long
/// long, 5 unsigned long long; the first that represents `v`.
pub fn int_kind(v: &BigInt, suf: &IntSuffix) -> Option<u8> {
    let kinds: &[u8] = match (suf.unsigned, suf.long, suf.llong, suf.hex) {
        (true, _, true, _) => &[5],
        (false, _, true, false) => &[4],
        (false, _, true, true) => &[4, 5],
        (true, true, _, _) => &[3, 5],
        (false, true, _, false) => &[2, 4],
        (false, true, _, true) => &[2, 3, 4, 5],
        (true, false, false, _) => &[1, 3, 5],
        (false, false, false, false) => &[0, 2, 4],
        (false, false, false, true) => &[0, 1, 2, 3, 4, 5],
    };
    let x = v.to_u128()?;
    kinds.iter().copied().find(|k| {
        x <= match k {
            0 => i32::MAX as u128,
            1 => u32::MAX as u128,
            2 | 4 => i64::MAX as u128,
            _ => u64::MAX as u128,
        }
    })
}

/// A hexadecimal floating constant `0x<ip>.<fp>p<exp>` rounded once to
/// nearest-even in binary64 or binary32 (`Float.from_parsed 2 mant exp`,
/// `Float32.from_parsed`): subnormals, overflow to infinity, any number
/// of digits (the bits past the first 112 only count as sticky).
fn hex_float_value(ip: &str, fp: &str, exp: &str, single: bool) -> f64 {
    let digs: Vec<u32> = ip.chars().chain(fp.chars()).map(|c| c.to_digit(16).unwrap()).collect();
    let first = match digs.iter().position(|d| *d != 0) {
        Some(k) => k,
        None => return 0.0,
    };
    let digs = &digs[first..];
    let take = digs.len().min(28);
    let mut acc: u128 = 0;
    for d in &digs[..take] {
        acc = acc * 16 + *d as u128;
    }
    let sticky = digs[take..].iter().any(|d| *d != 0);
    // exponent: saturated, it only matters up to the format range
    let (neg, ed) = match exp.as_bytes()[0] {
        b'-' => (true, &exp[1..]),
        b'+' => (false, &exp[1..]),
        _ => (false, exp),
    };
    let mut e: i64 = 0;
    for c in ed.bytes() {
        e = (e * 10 + (c - b'0') as i64).min(1 << 40);
    }
    if neg {
        e = -e;
    }
    let e2 = e + 4 * (digs.len() - take) as i64 - 4 * fp.len() as i64;
    let (p, emin, emax): (i64, i64, i64) = if single { (24, -149, 128) } else { (53, -1074, 1024) };
    let l = 128 - acc.leading_zeros() as i64;
    let mut ex = (e2 + l - p).max(emin);
    let sh = ex - e2;
    let mut m: u128 = if sh <= 0 {
        acc << (-sh) as u32
    } else {
        let (q, rem, half) = if sh >= 128 {
            (0, acc, None)
        } else {
            (acc >> sh, acc & ((1u128 << sh) - 1), Some(1u128 << (sh - 1)))
        };
        let up = match half {
            None => false,
            Some(h) => rem > h || (rem == h && (sticky || q & 1 == 1)),
        };
        q + up as u128
    };
    if m == 1u128 << p {
        m >>= 1;
        ex += 1;
    }
    let normal = m >= 1u128 << (p - 1);
    if single {
        let bits: u32 = if normal && ex + p > emax {
            0x7f80_0000
        } else if normal {
            (((ex + 23 + 127) as u32) << 23) | (m as u32 & 0x7f_ffff)
        } else {
            m as u32
        };
        f32::from_bits(bits) as f64
    } else {
        let bits: u64 = if normal && ex + p > emax {
            0x7ff0_0000_0000_0000
        } else if normal {
            (((ex + 52 + 1023) as u64) << 52) | (m as u64 & 0xf_ffff_ffff_ffff)
        } else {
            m as u64
        };
        f64::from_bits(bits)
    }
}
