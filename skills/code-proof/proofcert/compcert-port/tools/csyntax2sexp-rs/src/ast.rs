// SPDX-License-Identifier: LGPL-2.1-or-later
// Copyright (c) Institut National de Recherche en Informatique et en Automatique
// (INRIA): the CompCert 3.17 sources this file is ported from.
// Copyright (c) 2026 Meta Platforms, Inc. and affiliates: the Rust port.
//
// MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file is a Rust port
// of the constructors of `cfrontend/Csyntax.v` and `cfrontend/Ctypes.v`, and
// the printer of `export/ExportCsyntax.ml` (through our
// `compcert-port/tools/ExportSexp.ml`) of CompCert 3.17, written for
// csyntax2sexp-rs and changed since 2026-11-23 (the date of each change: the
// version history of the development repository). It is distributed solely
// under LGPL-2.1-or-later (the GNU Lesser General Public License, version 2.1
// or, at your option, any later version); the INRIA Non-Commercial License
// Agreement named in CompCert's original notices does not apply.

//! The CompCert C (`Csyntax`) AST as printed by `ExportSexp.ml`, plus the
//! s-expression printer.  This is a port of the *printing* half of
//! `compcert-port/tools/ExportSexp.ml` (our own module) and of the type /
//! expression / statement constructors of the LGPL `Csyntax`/`Ctypes`
//! modules extracted by `extraction_lgpl.v`.  Identifiers are kept as
//! source names here; they are turned into atoms by the interner in
//! `main.rs` at assembly time, in the order `C2C.convertProgram` interns
//! them.

use crate::big::BigInt;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    Signed,
    Unsigned,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntSize {
    I8,
    I16,
    I32,
    IBool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatSize {
    F32,
    F64,
}

/// `Ctypes.attr`, plus the C-level `const` qualifier.
///
/// `konst` is the `AConst` attribute of the C type (Elab's `C.typ`).
/// `C2C.convertAttr` drops it (`Ctypes.attr` has no such field), so it is
/// never printed and is ignored by equality: `Attr` compares as the
/// Csyntax attribute.  It is carried only so that `gvar_readonly` can be
/// computed as C2C does, from `Cutil.attributes_of_type` of the declared
/// type (`C2C.convertGlobvar`).
///
/// `ekind` is not an attribute either: it records the Elab integer kind
/// that `C2C.convertIkind` merges with another, `ISChar` (vs `IChar`) on
/// `Tint I8 Signed` and `ILongLong` / `IULongLong` (vs `ILong` /
/// `IULong`) on `Tlong`, `FLongDouble` (vs `FDouble`) on `Tfloat F64`; on an array type, that its size is unknown
/// (Elab's `TArray(_, None, _)`, an incomplete type, converted by C2C as
/// size 0 like a declared `[0]`).  Elab's `Cutil.combine_types` tells them apart
/// (`c ? lp : llp` has Elab type `void *`).  Never printed, ignored by
/// equality, and kept by `Type::noattr` / `Type::with_attr` (it belongs
/// to the type, not to its attributes).
#[derive(Clone, Debug)]
pub struct Attr {
    pub volatile: bool,
    /// Coq N (base-2 logarithm of the alignment), printed decimal.
    /// (Small integers: an alignment is at most 2^62, Elab.check_alignment.)
    pub alignas: Option<u8>,
    pub konst: bool,
    pub ekind: bool,
    /// The largest alignment requested by gcc's `aligned` (not
    /// `_Alignas`), base-2 logarithm: PackedStructs replaces only the
    /// `AAlignas` attributes of a member type.  Never printed, ignored by
    /// equality.
    pub galign: Option<u8>,
    /// The pointer sum of a subscript `a[i]` (C2C converts `a` before
    /// `i`, unlike a `+`).  Never printed, ignored by equality.
    pub index: bool,
    /// The alignment attribute of an enumeration's definition (`ei_attr`,
    /// base-2 logarithm), which Elab's layout counts (`Cutil.alignof` of
    /// `TEnum`) and C2C drops.  Never printed, ignored by equality.
    pub ealign: Option<u8>,
}
impl PartialEq for Attr {
    fn eq(&self, other: &Attr) -> bool {
        self.volatile == other.volatile && self.alignas == other.alignas
    }
}
impl Attr {
    pub fn none() -> Self {
        Attr { volatile: false, alignas: None, konst: false, ekind: false, galign: None, index: false, ealign: None }
    }
    /// No attribute, the Elab kind of `self` kept.
    pub fn kind_only(&self) -> Self {
        Attr { ekind: self.ekind, ..Attr::none() }
    }
}

/// The standard type qualifiers of Elab that reach this port:
/// `volatile` (kept by C2C as `attr_volatile`) and `const` (used for
/// `gvar_readonly` only).  `restrict` is dropped by C2C.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Quals {
    pub volatile: bool,
    pub konst: bool,
    /// `restrict` in a declarator (checked by Elab, dropped by C2C).
    pub restrict: bool,
}
impl Quals {
    pub fn is_empty(&self) -> bool {
        !self.volatile && !self.konst && !self.restrict
    }
    pub fn union(self, o: Quals) -> Quals {
        Quals {
            volatile: self.volatile || o.volatile,
            konst: self.konst || o.konst,
            restrict: self.restrict || o.restrict,
        }
    }
    pub fn to_attr(self) -> Attr {
        Attr { volatile: self.volatile, alignas: None, konst: self.konst, ekind: false, galign: None, index: false, ealign: None }
    }
    pub fn of_attr(a: &Attr) -> Quals {
        Quals { volatile: a.volatile, konst: a.konst, restrict: false }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CallConv {
    pub vararg: Option<BigInt>, // Z
    pub unproto: bool,
    pub structret: bool,
}
impl CallConv {
    pub fn default() -> Self {
        CallConv { vararg: None, unproto: false, structret: false }
    }
}

pub type Ident = String;

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    /// The qualifiers are Elab's only (C2C's `Tvoid` has none): ignored
    /// by equality and printing.
    Void(VQ),
    Int(IntSize, Sign, Attr),
    Long(Sign, Attr),
    Float(FloatSize, Attr),
    Ptr(Box<Type>, Attr),
    Array(Box<Type>, BigInt, Attr),
    Fun(Vec<Type>, Box<Type>, CallConv),
    Struct(Ident, Attr),
    Union(Ident, Attr),
}

/// The standard qualifiers of a `void` type, as Elab keeps them
/// (`TVoid attr`), for its compatibility checks.  Never printed, ignored by
/// equality.
#[derive(Clone, Copy, Debug, Default)]
pub struct VQ {
    pub konst: bool,
    pub volatile: bool,
}
impl PartialEq for VQ {
    fn eq(&self, _: &VQ) -> bool {
        true
    }
}

impl Type {
    pub fn noattr(&self) -> Type {
        match self {
            Type::Void(_) => Type::Void(VQ::default()),
            Type::Int(s, g, a) => Type::Int(*s, *g, a.kind_only()),
            Type::Long(g, a) => Type::Long(*g, a.kind_only()),
            Type::Float(s, a) => Type::Float(*s, a.kind_only()),
            Type::Ptr(t, _) => Type::Ptr(t.clone(), Attr::none()),
            Type::Array(t, n, a) => Type::Array(t.clone(), n.clone(), a.kind_only()),
            Type::Fun(a, r, cc) => Type::Fun(a.clone(), r.clone(), cc.clone()),
            Type::Struct(i, _) => Type::Struct(i.clone(), Attr::none()),
            Type::Union(i, _) => Type::Union(i.clone(), Attr::none()),
        }
    }
    pub fn attr(&self) -> Attr {
        match self {
            Type::Void(_) => Attr::none(),
            Type::Int(_, _, a)
            | Type::Long(_, a)
            | Type::Float(_, a)
            | Type::Ptr(_, a)
            | Type::Array(_, _, a)
            | Type::Struct(_, a)
            | Type::Union(_, a) => a.clone(),
            Type::Fun(..) => Attr::none(),
        }
    }
    /// `Cutil.add_attributes_type` restricted to the standard
    /// qualifiers: they are added to the top-level attributes, except
    /// that on an array type they go to the element type (recursively).
    /// Function and `void` types carry no Csyntax attributes.
    pub fn add_quals(&self, q: Quals) -> Type {
        if q.is_empty() {
            return self.clone();
        }
        let add = |a: &Attr| Attr {
            volatile: a.volatile || q.volatile,
            alignas: a.alignas.clone(),
            konst: a.konst || q.konst,
            ekind: a.ekind,
            galign: a.galign,
            index: a.index,
            ealign: a.ealign,
        };
        match self {
            Type::Void(v) => Type::Void(VQ { konst: v.konst || q.konst, volatile: v.volatile || q.volatile }),
            Type::Fun(..) => self.clone(),
            Type::Array(el, n, a) => Type::Array(Box::new(el.add_quals(q)), n.clone(), a.clone()),
            Type::Int(s, g, a) => Type::Int(*s, *g, add(a)),
            Type::Long(g, a) => Type::Long(*g, add(a)),
            Type::Float(s, a) => Type::Float(*s, add(a)),
            Type::Ptr(t, a) => Type::Ptr(t.clone(), add(a)),
            Type::Struct(i, a) => Type::Struct(i.clone(), add(a)),
            Type::Union(i, a) => Type::Union(i.clone(), add(a)),
        }
    }
    /// `Cutil.remove_attributes_type` of the standard qualifiers
    /// (top level, and the element types of an array type).
    pub fn remove_quals(&self) -> Type {
        let rm = |a: &Attr| Attr { volatile: false, alignas: a.alignas.clone(), konst: false, ekind: a.ekind, galign: a.galign, index: a.index, ealign: a.ealign };
        match self {
            Type::Void(_) => Type::Void(VQ::default()),
            Type::Fun(..) => self.clone(),
            Type::Array(el, n, a) => Type::Array(Box::new(el.remove_quals()), n.clone(), rm(a)),
            Type::Int(s, g, a) => Type::Int(*s, *g, rm(a)),
            Type::Long(g, a) => Type::Long(*g, rm(a)),
            Type::Float(s, a) => Type::Float(*s, rm(a)),
            Type::Ptr(t, a) => Type::Ptr(t.clone(), rm(a)),
            Type::Struct(i, a) => Type::Struct(i.clone(), rm(a)),
            Type::Union(i, a) => Type::Union(i.clone(), rm(a)),
        }
    }
    /// The qualifiers of `Cutil.attributes_of_type`: the top-level ones,
    /// united with those of the element type for an array type.
    pub fn quals_of_type(&self) -> Quals {
        match self {
            Type::Array(el, _, a) => Quals::of_attr(a).union(el.quals_of_type()),
            t => Quals::of_attr(&t.attr()),
        }
    }
    /// Does the type contain a `volatile` qualifier anywhere?
    pub fn mentions_volatile(&self) -> bool {
        match self {
            Type::Void(_) => false,
            Type::Ptr(t, a) | Type::Array(t, _, a) => a.volatile || t.mentions_volatile(),
            Type::Fun(args, r, _) => r.mentions_volatile() || args.iter().any(|t| t.mentions_volatile()),
            t => t.attr().volatile,
        }
    }
    /// The same type with the alternative Elab kind (`Attr::ekind`).
    pub fn with_kind(&self) -> Type {
        let k = |a: &Attr| Attr { ekind: true, ..a.clone() };
        match self {
            Type::Int(s, g, a) => Type::Int(*s, *g, k(a)),
            Type::Long(g, a) => Type::Long(*g, k(a)),
            Type::Float(s, a) => Type::Float(*s, k(a)),
            Type::Array(el, n, a) => Type::Array(el.clone(), n.clone(), k(a)),
            t => t.clone(),
        }
    }
    /// The Elab kind flag of an integer type (`Attr::ekind`).
    pub fn ekind(&self) -> bool {
        match self {
            Type::Int(_, _, a) | Type::Long(_, a) => a.ekind,
            _ => false,
        }
    }
    /// An array type of unknown size (`Attr::ekind` on arrays).
    pub fn is_unsized_array(&self) -> bool {
        matches!(self, Type::Array(_, _, a) if a.ekind)
    }
    /// The same array type, its size now known.
    pub fn sized(&self) -> Type {
        match self {
            Type::Array(el, n, a) => Type::Array(el.clone(), n.clone(), Attr { ekind: false, ..a.clone() }),
            t => t.clone(),
        }
    }
    pub fn with_attr(&self, a: Attr) -> Type {
        match self {
            Type::Void(_) => Type::Void(VQ { konst: a.konst, volatile: a.volatile }),
            Type::Int(s, g, old) => Type::Int(*s, *g, Attr { ekind: old.ekind, ..a }),
            Type::Long(g, old) => Type::Long(*g, Attr { ekind: old.ekind, ..a }),
            Type::Float(s, old) => Type::Float(*s, Attr { ekind: old.ekind, ..a }),
            Type::Ptr(t, _) => Type::Ptr(t.clone(), a),
            Type::Array(t, n, old) => Type::Array(t.clone(), n.clone(), Attr { ekind: old.ekind, ..a }),
            Type::Fun(..) => self.clone(),
            Type::Struct(i, _) => Type::Struct(i.clone(), a),
            Type::Union(i, _) => Type::Union(i.clone(), a),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Member {
    Plain(Ident, Type),
    Bitfield(Ident, IntSize, Sign, Attr, BigInt, bool),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Composite {
    pub id: Ident,
    pub is_union: bool,
    pub members: Vec<Member>,
    pub attr: Attr,
}

#[derive(Clone, Debug)]
pub enum Value {
    Undef,
    Int(BigInt),
    Long(BigInt),
    Float(u64),
    Single(u32),
    Ptr(BigInt, BigInt),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum UnOp {
    NotBool,
    NotInt,
    Neg,
    AbsFloat,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
}

#[derive(Clone, Debug)]
pub enum BitfieldKind {
    Full,
    Bits(IntSize, Sign, BigInt, BigInt),
}

#[derive(Clone, Debug)]
pub enum Expr {
    Val(Value, Type),
    Var(Ident, Type),
    Field(Box<Expr>, Ident, Type),
    ValOf(Box<Expr>, Type),
    Deref(Box<Expr>, Type),
    AddrOf(Box<Expr>, Type),
    UnOp(UnOp, Box<Expr>, Type),
    BinOp(BinOp, Box<Expr>, Box<Expr>, Type),
    Cast(Box<Expr>, Type),
    SeqAnd(Box<Expr>, Box<Expr>, Type),
    SeqOr(Box<Expr>, Box<Expr>, Type),
    Cond(Box<Expr>, Box<Expr>, Box<Expr>, Type),
    SizeOf(Type, Type),
    AlignOf(Type, Type),
    Assign(Box<Expr>, Box<Expr>, Type),
    AssignOp(BinOp, Box<Expr>, Box<Expr>, Type, Type),
    PostIncr(bool, Box<Expr>, Type), // true = incr
    Comma(Box<Expr>, Box<Expr>, Type),
    Call(Box<Expr>, Vec<Expr>, Type),
    Builtin(Box<ExtFun>, Vec<Type>, Vec<Expr>, Type),
    Loc(BigInt, BigInt, Box<BitfieldKind>, Type),
    Paren(Box<Expr>, Type, Type),
    /// Elab's `EUnop(Oplus, e)` over a `,` expression, kept until
    /// StructPassing (whose `Cutil.ecomma` does not re-associate through
    /// it) and Unblock's `ecommalist`; C2C drops it (`strip_plus`).
    Plus(Box<Expr>),
}

impl Expr {
    pub fn ty(&self) -> Type {
        match self {
            Expr::Val(_, t)
            | Expr::Var(_, t)
            | Expr::Field(_, _, t)
            | Expr::ValOf(_, t)
            | Expr::Deref(_, t)
            | Expr::AddrOf(_, t)
            | Expr::UnOp(_, _, t)
            | Expr::BinOp(_, _, _, t)
            | Expr::Cast(_, t)
            | Expr::SeqAnd(_, _, t)
            | Expr::SeqOr(_, _, t)
            | Expr::Cond(_, _, _, t)
            | Expr::SizeOf(_, t)
            | Expr::AlignOf(_, t)
            | Expr::Assign(_, _, t)
            | Expr::AssignOp(_, _, _, _, t)
            | Expr::PostIncr(_, _, t)
            | Expr::Comma(_, _, t)
            | Expr::Call(_, _, t)
            | Expr::Builtin(_, _, _, t)
            | Expr::Loc(_, _, _, t)
            | Expr::Paren(_, _, t) => t.clone(),
            Expr::Plus(e) => e.ty(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Skip,
    Do(Expr),
    Seq(Box<Stmt>, Box<Stmt>),
    If(Expr, Box<Stmt>, Box<Stmt>),
    While(Expr, Box<Stmt>),
    DoWhile(Expr, Box<Stmt>),
    For(Box<Stmt>, Expr, Box<Stmt>, Box<Stmt>),
    Break,
    Continue,
    Return(Option<Expr>),
    Switch(Expr, Vec<(Option<BigInt>, Stmt)>),
    Label(Ident, Box<Stmt>),
    Goto(Ident),
    /// Temporary, produced only while parsing a switch body and removed
    /// by the SwitchNorm transformation; never printed.
    Case(BigInt, Box<Stmt>),
    /// Ditto, for `default:`.
    Default(Box<Stmt>),
}

pub fn seq(a: Stmt, b: Stmt) -> Stmt {
    match (a, b) {
        (Stmt::Skip, b) => b,
        (a, Stmt::Skip) => a,
        (a, b) => Stmt::Seq(Box::new(a), Box::new(b)),
    }
}

/// Right-associated sequence of a block's items (Elab builds `Sseq`
/// right-nested; empty statements vanish through `seq`).
pub fn seq_of(stmts: Vec<Stmt>) -> Stmt {
    let mut acc = Stmt::Skip;
    for s in stmts.into_iter().rev() {
        acc = seq(s, acc);
    }
    acc
}

#[derive(Clone, Debug)]
pub enum ExtFun {
    External(String, Signature),
    Builtin(String, Signature),
    Runtime(String, Signature),
    VLoad(Chunk),
    VStore(Chunk),
    Malloc,
    Free,
    Memcpy(BigInt, BigInt),
    Annot(BigInt, String, Vec<Bty>),
    AnnotVal(BigInt, String, Bty),
    InlineAsm(String, Signature, Vec<String>),
    Debug(BigInt, BigInt, Vec<Bty>),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Bty {
    TInt,
    TFloat,
    TLong,
    TSingle,
    TAny32,
    TAny64,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Xty {
    XBool,
    XInt8Signed,
    XInt8Unsigned,
    XInt16Signed,
    XInt16Unsigned,
    XInt,
    XFloat,
    XLong,
    XSingle,
    XPtr,
    XAny32,
    XAny64,
    Xvoid,
}
#[derive(Clone, Debug)]
pub struct Signature {
    pub args: Vec<Xty>,
    pub res: Xty,
    pub cc: CallConv,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Chunk {
    Mbool,
    Mint8signed,
    Mint8unsigned,
    Mint16signed,
    Mint16unsigned,
    Mint32,
    Mint64,
    Mfloat32,
    Mfloat64,
    Many32,
    Many64,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub ret: Type,
    pub cc: CallConv,
    pub params: Vec<(Ident, Type)>,
    pub vars: Vec<(Ident, Type)>,
    pub body: Stmt,
}

#[derive(Clone, Debug)]
pub enum FunDef {
    Internal(Function),
    External(ExtFun, Vec<Type>, Type, CallConv),
}

#[derive(Clone, Debug)]
pub enum InitData {
    I8(BigInt),
    I16(BigInt),
    I32(BigInt),
    I64(BigInt),
    F32(u32),
    F64(u64),
    Space(BigInt),
    AddrOf(Ident, BigInt),
}

#[derive(Clone, Debug)]
pub struct GlobVar {
    pub ty: Type,
    pub init: Vec<InitData>,
    pub readonly: bool,
    pub volatile: bool,
}

#[derive(Clone, Debug)]
pub enum GlobDef {
    Fun(FunDef),
    Var(GlobVar),
}

pub struct Program {
    pub source: String,
    pub first_unused: BigInt,
    pub names: Vec<(BigInt, String)>, // sorted by atom
    pub types: Vec<Composite>,
    pub defs: Vec<(Ident, GlobDef)>,
    pub public: Vec<Ident>,
    pub main: Ident,
}

// ---------------------------------------------------------------------
// S-expression tree and the OCaml Format (margin 100, hv boxes) printer.

#[derive(Clone, Debug)]
pub enum S {
    A(String),
    L(Vec<S>),
}

pub fn a(s: impl Into<String>) -> S {
    S::A(s.into())
}
pub fn l(v: Vec<S>) -> S {
    S::L(v)
}
pub fn node(tag: &str, mut body: Vec<S>) -> S {
    let mut v = Vec::with_capacity(body.len() + 1);
    v.push(a(tag));
    v.append(&mut body);
    S::L(v)
}
pub fn list(items: Vec<S>) -> S {
    S::L(items)
}

fn flat(s: &S, out: &mut String) {
    match s {
        S::A(t) => out.push_str(t),
        S::L(items) => {
            out.push('(');
            for (i, it) in items.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                flat(it, out);
            }
            out.push(')');
        }
    }
}

/// A faithful port of OCaml's `Format` engine specialized to what
/// `ExportSexp.ml` uses: hv boxes of offset 1 at margin 100 (hence
/// max_indent = 100 - 10 = 90), space break hints, and text.  The
/// token queue, the scan stack (box sizes) and `advance_left` follow
/// `stdlib/format.ml` (OCaml 4.14), which is what decides the exact
/// line breaks of the reference output.
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

const PP_INFINITY: i64 = 1_000_000_010;

#[derive(Clone, Copy, PartialEq)]
enum BoxKind {
    Hv,
    Fits,
    HovSys,
}

#[derive(Clone)]
enum TokKind {
    Text(String),
    Break,
    Begin,
    End,
}

struct Tok {
    size: i64,
    len: i64,
    kind: TokKind,
}

type TokRef = Rc<RefCell<Tok>>;

pub struct Printer {
    pub margin: i64,
    max_indent: i64,
    out: String,
    space_left: i64,
    current_indent: i64,
    is_new_line: bool,
    left_total: i64,
    right_total: i64,
    queue: VecDeque<TokRef>,
    scan_stack: Vec<TokRef>,
    format_stack: Vec<(BoxKind, i64)>,
    depth: i64,
    /// Where the text goes as it is decided (else it accumulates in
    /// `out`), and the first write error.
    sink: Option<Box<dyn std::io::Write>>,
    io_err: Option<std::io::Error>,
}

fn format_trace() -> bool {
    use std::sync::OnceLock;
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("FORMAT_TRACE").is_ok())
}

fn full_buffer() -> bool {
    use std::sync::OnceLock;
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("FULL_BUFFER").is_ok())
}

impl Printer {
    pub fn new() -> Self {
        let mut p = Printer {
            margin: 100,
            // Format's pp_max_indent stays at 78 - 10 = 68:
            // pp_set_margin does not raise it
            max_indent: 68,
            out: String::new(),
            space_left: 100,
            current_indent: 0,
            is_new_line: true,
            left_total: 1,
            right_total: 1,
            queue: VecDeque::new(),
            scan_stack: Vec::new(),
            format_stack: Vec::new(),
            depth: 1,
            sink: None,
            io_err: None,
        };
        // the always-open system box (hovbox)
        let sys = Rc::new(RefCell::new(Tok {
            size: -1,
            len: 0,
            kind: TokKind::Begin,
        }));
        p.queue.push_back(sys.clone());
        // initialize_scan_stack's dummy, then the system token
        p.scan_stack.push(Rc::new(RefCell::new(Tok {
            size: -1,
            len: 0,
            kind: TokKind::Text(String::new()),
        })));
        p.scan_stack.push(sys);
        p
    }

    fn enqueue(&mut self, tok: TokRef) {
        // format.ml: pp_enqueue only enqueues; `advance_left` runs
        // only from enqueuing *text* (enqueue_string_as)
        let len = tok.borrow().len;
        self.right_total += len;
        self.queue.push_back(tok);
    }

    fn advance_left(&mut self) {
        loop {
            let head = match self.queue.front() {
                None => break,
                Some(t) => t.clone(),
            };
            let (size, len) = {
                let t = head.borrow();
                (t.size, t.len)
            };
            let pending = self.right_total - self.left_total;
            if size >= 0 || pending >= self.space_left {
                self.queue.pop_front();
                let sz = if size >= 0 { size } else { PP_INFINITY };
                self.format_token(&head.borrow().kind.clone(), sz);
                self.left_total += len;
            } else {
                break;
            }
        }
    }

    fn break_new_line(&mut self, width: i64, offset: i64) {
        // format_string before/after are empty for our breaks
        self.out.push('\n');
        self.is_new_line = true;
        let indent = (self.margin - width + offset).min(self.max_indent);
        self.current_indent = indent;
        self.space_left = self.margin - self.current_indent;
        for _ in 0..indent {
            self.out.push(' ');
        }
    }

    fn break_same_line(&mut self) {
        self.space_left -= 1;
        self.out.push(' ');
        self.is_new_line = false;
    }

    fn force_break_line(&mut self) {
        // format.ml pp_force_break_line: no-op for Pp_fits / Pp_hbox
        if let Some((kind, width)) = self.format_stack.last().cloned() {
            if width > self.space_left && kind == BoxKind::Hv {
                self.break_new_line(width, 0);
            }
        } else {
            self.out.push('\n');
            self.is_new_line = true;
        }
    }

    fn format_token(&mut self, kind: &TokKind, size: i64) {
        match kind {
            TokKind::Text(s) => {
                self.space_left -= s.len() as i64;
                self.out.push_str(s);
                self.is_new_line = false;
            }
            TokKind::Begin => {
                let insertion = self.margin - self.space_left;
                if format_trace() && insertion >= 66 {
                    let nxt = self
                        .queue
                        .get(1)
                        .map(|t| match &t.borrow().kind {
                            TokKind::Text(s) => s.chars().take(28).collect::<String>(),
                            _ => "?".to_string(),
                        })
                        .unwrap_or_default();
                    eprintln!(
                        "BEGIN col={} size={} space_left={} fits={} next={}",
                        insertion,
                        size,
                        self.space_left,
                        size <= self.space_left,
                        nxt
                    );
                }
                if insertion > self.max_indent {
                    self.force_break_line();
                }
                let width = self.space_left - 1;
                let bk = if size > self.space_left {
                    BoxKind::Hv
                } else {
                    BoxKind::Fits
                };
                // the system box: size is infinite, kept hovbox
                let bk = if self.format_stack.is_empty() && self.depth == 1 && self.current_indent == 0 && size >= PP_INFINITY {
                    BoxKind::HovSys
                } else {
                    bk
                };
                self.format_stack.push((bk, width));
            }
            TokKind::End => {
                self.format_stack.pop();
            }
            TokKind::Break => {
                if let Some((kind, width)) = self.format_stack.last().cloned() {
                    match kind {
                        BoxKind::Fits | BoxKind::HovSys => self.break_same_line(),
                        BoxKind::Hv => {
                            let w = width;
                            self.break_new_line(w, 0);
                        }
                    }
                }
            }
        }
    }

    fn text(&mut self, s: &str) {
        let len = s.len() as i64;
        self.enqueue(Rc::new(RefCell::new(Tok {
            size: len,
            len,
            kind: TokKind::Text(s.to_string()),
        })));
        if !full_buffer() {
            self.advance_left();
        }
        if self.out.len() >= 1 << 20 {
            self.flush_out();
        }
    }

    /// Hand the decided text to the sink (the text in `out` is final:
    /// `advance_left` only appends).
    fn flush_out(&mut self) {
        if let Some(w) = self.sink.as_mut() {
            if self.io_err.is_none() {
                if let Err(e) = w.write_all(self.out.as_bytes()) {
                    self.io_err = Some(e);
                }
            }
            self.out.clear();
        }
    }

    fn open_box(&mut self) {
        self.depth += 1;
        let tok = Rc::new(RefCell::new(Tok {
            size: -self.right_total,
            len: 0,
            kind: TokKind::Begin,
        }));
        self.enqueue(tok.clone());
        self.scan_stack.push(tok);
    }

    fn set_size(&mut self, ty: bool) {
        // mirrors format.ml's set_size: completes/pops a break (ty)
        // or a box begin (!ty) if it is on top of the scan stack, and
        // resets the stack if its top is obsolete (cannot happen with
        // this token stream, where left_total only grows).
        let top = match self.scan_stack.last() {
            None => return,
            Some(t) => t.clone(),
        };
        let is_break_or_begin = {
            let t = top.borrow();
            matches!(t.kind, TokKind::Break | TokKind::Begin)
        };
        if !is_break_or_begin {
            return;
        }
        let complete = {
            let t = top.borrow();
            (ty && matches!(t.kind, TokKind::Break))
                || (!ty && matches!(t.kind, TokKind::Begin))
        };
        if complete {
            let cur = top.borrow().size;
            top.borrow_mut().size = self.right_total + cur;
            self.scan_stack.pop();
        }
    }

    fn close_box(&mut self) {
        if self.depth > 1 {
            self.enqueue(Rc::new(RefCell::new(Tok {
                size: 0,
                len: 0,
                kind: TokKind::End,
            })));
            self.set_size(true);
            self.set_size(false);
            self.depth -= 1;
        }
    }

    fn break_hint(&mut self) {
        let tok = Rc::new(RefCell::new(Tok {
            size: -self.right_total,
            len: 1,
            kind: TokKind::Break,
        }));
        self.enqueue(tok.clone());
        self.set_size(true);
        self.scan_stack.push(tok);
    }

    /// `finish` for a printer with a sink: the rest of the text, then
    /// the first write error if any.
    pub fn finish_stream(mut self) -> std::io::Result<()> {
        while self.depth > 1 {
            self.close_box();
        }
        self.right_total = PP_INFINITY;
        self.advance_left();
        self.out.push('\n');
        self.flush_out();
        if let Some(w) = self.sink.as_mut() {
            if self.io_err.is_none() {
                if let Err(e) = w.flush() {
                    self.io_err = Some(e);
                }
            }
        }
        match self.io_err.take() {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    pub fn finish(mut self) -> String {
        while self.depth > 1 {
            self.close_box();
        }
        self.right_total = PP_INFINITY;
        self.advance_left();
        self.out.push('\n');
        self.out
    }

    pub fn write(&mut self, s: &S) {
        match s {
            S::A(t) => {
                self.text(t);
            }
            S::L(items) => {
                self.open_box();
                self.text("(");
                for (i, it) in items.iter().enumerate() {
                    if i > 0 {
                        self.break_hint();
                    }
                    self.write(it);
                }
                self.text(")");
                self.close_box();
            }
        }
    }

    pub fn newline(&mut self) {
        // the trailing newline is the flush's own, see finish()
    }
}

// ---------------------------------------------------------------------
// Printing of the AST (ExportSexp.ml), given the atom table.

pub struct Ctx {
    pub atoms: HashMap<String, BigInt>,
    pub canonical: bool,
}

impl Ctx {
    pub fn id(&self, name: &str) -> S {
        match self.atoms.get(name) {
            Some(v) => a(v.to_decimal()),
            None => {
                if self.canonical {
                    // canonical atoms are a pure function of the name;
                    // not every atom appears in the printed names table
                    a(crate::big::pos_of_string(name).to_decimal())
                } else {
                    a(format!("${}", name))
                }
            }
        }
    }
}

pub fn str_sexp(s: &str) -> S {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 32 || (c as u32) > 126 => {
                for b in c.to_string().as_bytes() {
                    out.push_str(&format!("\\x{:02x}", b));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    a(out)
}

fn bool_s(b: bool) -> S {
    a(if b { "t" } else { "f" })
}
fn sign_s(g: Sign) -> S {
    a(match g {
        Sign::Signed => "signed",
        Sign::Unsigned => "unsigned",
    })
}
fn intsize_s(s: IntSize) -> S {
    a(match s {
        IntSize::I8 => "I8",
        IntSize::I16 => "I16",
        IntSize::I32 => "I32",
        IntSize::IBool => "IBool",
    })
}
fn floatsize_s(s: FloatSize) -> S {
    a(match s {
        FloatSize::F32 => "F32",
        FloatSize::F64 => "F64",
    })
}
fn attr_s(at: &Attr) -> S {
    node(
        "attr",
        vec![
            bool_s(at.volatile),
            match &at.alignas {
                None => a("none"),
                Some(n) => node("some", vec![a(n.to_string())]),
            },
        ],
    )
}
fn cc_s(cc: &CallConv) -> S {
    node(
        "cc",
        vec![
            match &cc.vararg {
                None => a("none"),
                Some(n) => node("some", vec![a(n.to_decimal())]),
            },
            bool_s(cc.unproto),
            bool_s(cc.structret),
        ],
    )
}

pub fn typ_s(ctx: &Ctx, t: &Type) -> S {
    match t {
        Type::Void(_) => a("void"),
        Type::Int(sz, sg, at) => node("int", vec![intsize_s(*sz), sign_s(*sg), attr_s(at)]),
        Type::Long(sg, at) => node("long", vec![sign_s(*sg), attr_s(at)]),
        Type::Float(sz, at) => node("float", vec![floatsize_s(*sz), attr_s(at)]),
        Type::Ptr(u, at) => node("ptr", vec![typ_s(ctx, u), attr_s(at)]),
        Type::Array(u, n, at) => node("array", vec![typ_s(ctx, u), a(n.to_decimal()), attr_s(at)]),
        Type::Fun(args, r, cc) => node(
            "fun",
            vec![list(args.iter().map(|x| typ_s(ctx, x)).collect()), typ_s(ctx, r), cc_s(cc)],
        ),
        Type::Struct(id, at) => node("struct", vec![ctx.id(id), attr_s(at)]),
        Type::Union(id, at) => node("union", vec![ctx.id(id), attr_s(at)]),
    }
}

fn member_s(ctx: &Ctx, m: &Member) -> S {
    match m {
        Member::Plain(id, t) => node("plain", vec![ctx.id(id), typ_s(ctx, t)]),
        Member::Bitfield(id, sz, sg, at, w, pad) => node(
            "bitfield",
            vec![ctx.id(id), intsize_s(*sz), sign_s(*sg), attr_s(at), a(w.to_decimal()), bool_s(*pad)],
        ),
    }
}

fn bty_s(b: Bty) -> S {
    a(match b {
        Bty::TInt => "tint",
        Bty::TFloat => "tfloat",
        Bty::TLong => "tlong",
        Bty::TSingle => "tsingle",
        Bty::TAny32 => "tany32",
        Bty::TAny64 => "tany64",
    })
}
fn xty_s(x: Xty) -> S {
    a(match x {
        Xty::XBool => "xbool",
        Xty::XInt8Signed => "xint8s",
        Xty::XInt8Unsigned => "xint8u",
        Xty::XInt16Signed => "xint16s",
        Xty::XInt16Unsigned => "xint16u",
        Xty::XInt => "xint",
        Xty::XFloat => "xfloat",
        Xty::XLong => "xlong",
        Xty::XSingle => "xsingle",
        Xty::XPtr => "xptr",
        Xty::XAny32 => "xany32",
        Xty::XAny64 => "xany64",
        Xty::Xvoid => "xvoid",
    })
}
fn sig_s(sg: &Signature) -> S {
    node(
        "sig",
        vec![list(sg.args.iter().map(|x| xty_s(*x)).collect()), xty_s(sg.res), cc_s(&sg.cc)],
    )
}
fn chunk_s(c: Chunk) -> S {
    a(match c {
        Chunk::Mbool => "mbool",
        Chunk::Mint8signed => "mint8s",
        Chunk::Mint8unsigned => "mint8u",
        Chunk::Mint16signed => "mint16s",
        Chunk::Mint16unsigned => "mint16u",
        Chunk::Mint32 => "mint32",
        Chunk::Mint64 => "mint64",
        Chunk::Mfloat32 => "mfloat32",
        Chunk::Mfloat64 => "mfloat64",
        Chunk::Many32 => "many32",
        Chunk::Many64 => "many64",
    })
}

pub fn extfun_s(ef: &ExtFun) -> S {
    match ef {
        ExtFun::External(n, sg) => node("ef_external", vec![str_sexp(n), sig_s(sg)]),
        ExtFun::Builtin(n, sg) => node("ef_builtin", vec![str_sexp(n), sig_s(sg)]),
        ExtFun::Runtime(n, sg) => node("ef_runtime", vec![str_sexp(n), sig_s(sg)]),
        ExtFun::VLoad(c) => node("ef_vload", vec![chunk_s(*c)]),
        ExtFun::VStore(c) => node("ef_vstore", vec![chunk_s(*c)]),
        ExtFun::Malloc => a("ef_malloc"),
        ExtFun::Free => a("ef_free"),
        ExtFun::Memcpy(sz, al) => node("ef_memcpy", vec![a(sz.to_decimal()), a(al.to_decimal())]),
        ExtFun::Annot(k, t, tys) => node(
            "ef_annot",
            vec![a(k.to_decimal()), str_sexp(t), list(tys.iter().map(|x| bty_s(*x)).collect())],
        ),
        ExtFun::AnnotVal(k, t, ty) => {
            node("ef_annot_val", vec![a(k.to_decimal()), str_sexp(t), bty_s(*ty)])
        }
        ExtFun::InlineAsm(t, sg, clob) => node(
            "ef_inline_asm",
            vec![str_sexp(t), sig_s(sg), list(clob.iter().map(|x| str_sexp(x)).collect())],
        ),
        ExtFun::Debug(k, t, tys) => node(
            "ef_debug",
            vec![a(k.to_decimal()), a(t.to_decimal()), list(tys.iter().map(|x| bty_s(*x)).collect())],
        ),
    }
}

fn value_s(v: &Value) -> S {
    match v {
        Value::Undef => a("vundef"),
        Value::Int(n) => node("vint", vec![a(n.to_decimal())]),
        Value::Long(n) => node("vlong", vec![a(n.to_decimal())]),
        Value::Float(b) => node("vfloat", vec![a(BigInt::from_u128(*b as u128).to_decimal())]),
        Value::Single(b) => node("vsingle", vec![a(BigInt::from_u128(*b as u128).to_decimal())]),
        Value::Ptr(b, o) => node("vptr", vec![a(b.to_decimal()), a(o.to_decimal())]),
    }
}

fn unop_s(o: UnOp) -> S {
    a(match o {
        UnOp::NotBool => "notbool",
        UnOp::NotInt => "notint",
        UnOp::Neg => "neg",
        UnOp::AbsFloat => "absfloat",
    })
}
fn binop_s(o: BinOp) -> S {
    a(match o {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::Div => "div",
        BinOp::Mod => "mod",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Xor => "xor",
        BinOp::Shl => "shl",
        BinOp::Shr => "shr",
        BinOp::Eq => "eq",
        BinOp::Ne => "ne",
        BinOp::Lt => "lt",
        BinOp::Gt => "gt",
        BinOp::Le => "le",
        BinOp::Ge => "ge",
    })
}

pub fn expr_s(ctx: &Ctx, e: &Expr) -> S {
    match e {
        Expr::Plus(e) => expr_s(ctx, e),
        Expr::Val(v, t) => node("val", vec![value_s(v), typ_s(ctx, t)]),
        Expr::Var(x, t) => node("var", vec![ctx.id(x), typ_s(ctx, t)]),
        Expr::Field(l, f, t) => node("field", vec![expr_s(ctx, l), ctx.id(f), typ_s(ctx, t)]),
        Expr::ValOf(l, t) => node("valof", vec![expr_s(ctx, l), typ_s(ctx, t)]),
        Expr::Deref(r, t) => node("deref", vec![expr_s(ctx, r), typ_s(ctx, t)]),
        Expr::AddrOf(l, t) => node("addrof", vec![expr_s(ctx, l), typ_s(ctx, t)]),
        Expr::UnOp(o, r, t) => node("unop", vec![unop_s(*o), expr_s(ctx, r), typ_s(ctx, t)]),
        Expr::BinOp(o, x, y, t) => {
            node("binop", vec![binop_s(*o), expr_s(ctx, x), expr_s(ctx, y), typ_s(ctx, t)])
        }
        Expr::Cast(r, t) => node("cast", vec![expr_s(ctx, r), typ_s(ctx, t)]),
        Expr::SeqAnd(x, y, t) => node("seqand", vec![expr_s(ctx, x), expr_s(ctx, y), typ_s(ctx, t)]),
        Expr::SeqOr(x, y, t) => node("seqor", vec![expr_s(ctx, x), expr_s(ctx, y), typ_s(ctx, t)]),
        Expr::Cond(x, y, z, t) => node(
            "cond",
            vec![expr_s(ctx, x), expr_s(ctx, y), expr_s(ctx, z), typ_s(ctx, t)],
        ),
        Expr::SizeOf(t1, t) => node("sizeof", vec![typ_s(ctx, t1), typ_s(ctx, t)]),
        Expr::AlignOf(t1, t) => node("alignof", vec![typ_s(ctx, t1), typ_s(ctx, t)]),
        Expr::Assign(l, r, t) => node("assign", vec![expr_s(ctx, l), expr_s(ctx, r), typ_s(ctx, t)]),
        Expr::AssignOp(o, l, r, tres, t) => node(
            "assignop",
            vec![binop_s(*o), expr_s(ctx, l), expr_s(ctx, r), typ_s(ctx, tres), typ_s(ctx, t)],
        ),
        Expr::PostIncr(incr, l, t) => node(
            "postincr",
            vec![a(if *incr { "incr" } else { "decr" }), expr_s(ctx, l), typ_s(ctx, t)],
        ),
        Expr::Comma(x, y, t) => node("comma", vec![expr_s(ctx, x), expr_s(ctx, y), typ_s(ctx, t)]),
        Expr::Call(f, args, t) => node(
            "call",
            vec![
                expr_s(ctx, f),
                list(args.iter().map(|x| expr_s(ctx, x)).collect()),
                typ_s(ctx, t),
            ],
        ),
        Expr::Builtin(ef, tys, args, t) => node(
            "builtin",
            vec![
                extfun_s(ef),
                list(tys.iter().map(|x| typ_s(ctx, x)).collect()),
                list(args.iter().map(|x| expr_s(ctx, x)).collect()),
                typ_s(ctx, t),
            ],
        ),
        Expr::Loc(b, o, bf, t) => node(
            "loc",
            vec![
                a(b.to_decimal()),
                a(o.to_decimal()),
                match &**bf {
                    BitfieldKind::Full => a("full"),
                    BitfieldKind::Bits(sz, sg, po, w) => node(
                        "bits",
                        vec![intsize_s(*sz), sign_s(*sg), a(po.to_decimal()), a(w.to_decimal())],
                    ),
                },
                typ_s(ctx, t),
            ],
        ),
        Expr::Paren(r, tc, t) => node("paren", vec![expr_s(ctx, r), typ_s(ctx, tc), typ_s(ctx, t)]),
    }
}

pub fn stmt_s(ctx: &Ctx, s: &Stmt) -> S {
    match s {
        Stmt::Skip => a("skip"),
        Stmt::Do(e) => node("do", vec![expr_s(ctx, e)]),
        Stmt::Seq(x, y) => node("seq", vec![stmt_s(ctx, x), stmt_s(ctx, y)]),
        Stmt::If(e, x, y) => node("if", vec![expr_s(ctx, e), stmt_s(ctx, x), stmt_s(ctx, y)]),
        Stmt::While(e, x) => node("while", vec![expr_s(ctx, e), stmt_s(ctx, x)]),
        Stmt::DoWhile(e, x) => node("dowhile", vec![expr_s(ctx, e), stmt_s(ctx, x)]),
        Stmt::For(i, e, inc, body) => node(
            "for",
            vec![stmt_s(ctx, i), expr_s(ctx, e), stmt_s(ctx, inc), stmt_s(ctx, body)],
        ),
        Stmt::Break => a("break"),
        Stmt::Continue => a("continue"),
        Stmt::Return(None) => a("return"),
        Stmt::Return(Some(e)) => node("return", vec![expr_s(ctx, e)]),
        Stmt::Switch(e, cases) => node(
            "switch",
            vec![
                expr_s(ctx, e),
                list(
                    cases
                        .iter()
                        .map(|(c, s)| match c {
                            None => node("default", vec![stmt_s(ctx, s)]),
                            Some(n) => node("case", vec![a(n.to_decimal()), stmt_s(ctx, s)]),
                        })
                        .collect(),
                ),
            ],
        ),
        Stmt::Label(l, s) => node("label", vec![ctx.id(l), stmt_s(ctx, s)]),
        Stmt::Goto(l) => node("goto", vec![ctx.id(l)]),
        Stmt::Case(..) | Stmt::Default(..) => {
            unreachable!("case/default survived switch normalization")
        }
    }
}

fn init_s(ctx: &Ctx, i: &InitData) -> S {
    match i {
        InitData::I8(n) => node("i8", vec![a(n.to_decimal())]),
        InitData::I16(n) => node("i16", vec![a(n.to_decimal())]),
        InitData::I32(n) => node("i32", vec![a(n.to_decimal())]),
        InitData::I64(n) => node("i64", vec![a(n.to_decimal())]),
        InitData::F32(b) => node("f32", vec![a(BigInt::from_u128(*b as u128).to_decimal())]),
        InitData::F64(b) => node("f64", vec![a(BigInt::from_u128(*b as u128).to_decimal())]),
        InitData::Space(n) => node("space", vec![a(n.to_decimal())]),
        InitData::AddrOf(id, o) => node("addrof", vec![ctx.id(id), a(o.to_decimal())]),
    }
}

/// One definition (`program_s`'s `defs` items).
pub fn def_s(ctx: &Ctx, id: &str, g: &GlobDef) -> S {
    match g {
                GlobDef::Fun(fd) => node(
                    "gfun",
                    vec![
                        ctx.id(id),
                        match fd {
                            FunDef::Internal(f) => node(
                                "internal",
                                vec![node(
                                    "fn",
                                    vec![
                                        typ_s(ctx, &f.ret),
                                        cc_s(&f.cc),
                                        list(
                                            f.params
                                                .iter()
                                                .map(|(n, t)| {
                                                    list(vec![ctx.id(n), typ_s(ctx, t)])
                                                })
                                                .collect(),
                                        ),
                                        list(
                                            f.vars
                                                .iter()
                                                .map(|(n, t)| {
                                                    list(vec![ctx.id(n), typ_s(ctx, t)])
                                                })
                                                .collect(),
                                        ),
                                        stmt_s(ctx, &f.body),
                                    ],
                                )],
                            ),
                            FunDef::External(ef, args, res, cc) => node(
                                "external",
                                vec![
                                    extfun_s(ef),
                                    list(args.iter().map(|t| typ_s(ctx, t)).collect()),
                                    typ_s(ctx, res),
                                    cc_s(cc),
                                ],
                            ),
                        },
                    ],
                ),
                GlobDef::Var(v) => node(
                    "gvar",
                    vec![
                        ctx.id(id),
                        node(
                            "globvar",
                            vec![
                                typ_s(ctx, &v.ty),
                                list(v.init.iter().map(|i| init_s(ctx, i)).collect()),
                                bool_s(v.readonly),
                                bool_s(v.volatile),
                            ],
                        ),
                    ],
                ),
    }
}

pub fn program_s(ctx: &Ctx, p: &Program) -> S {
    let names = list(
        p.names
            .iter()
            .map(|(k, v)| list(vec![a(k.to_decimal()), str_sexp(v)]))
            .collect(),
    );
    let types = list(
        p.types
            .iter()
            .map(|c| {
                node(
                    "composite",
                    vec![
                        ctx.id(&c.id),
                        a(if c.is_union { "union" } else { "struct" }),
                        list(c.members.iter().map(|m| member_s(ctx, m)).collect()),
                        attr_s(&c.attr),
                    ],
                )
            })
            .collect(),
    );
    let defs = list(p.defs.iter().map(|(id, g)| def_s(ctx, id, g)).collect());
    node(
        "program",
        vec![
            node("source", vec![str_sexp(&p.source)]),
            node("first-unused-ident", vec![a(p.first_unused.to_decimal())]),
            node("names", vec![names]),
            node("types", vec![types]),
            node("defs", vec![defs]),
            node("public", vec![list(p.public.iter().map(|id| ctx.id(id)).collect())]),
            node("main", vec![ctx.id(&p.main)]),
        ],
    )
}

pub fn print_program(ctx: &Ctx, p: &Program) -> String {
    let mut pr = Printer::new();
    pr.write(&program_s(ctx, p));
    pr.newline();
    pr.finish()
}

/// `print_program`, written to `w` as it is laid out, without building
/// the whole tree: each definition, and each statement of a sequence,
/// is turned into its tree and printed in turn (the same tokens as
/// `pr.write(&program_s(ctx, p))`).
pub fn print_program_to(ctx: &Ctx, p: &Program, w: Box<dyn std::io::Write>) -> std::io::Result<()> {
    let mut pr = Printer::new();
    pr.sink = Some(w);
    // every item but the definitions
    let shell = Program {
        source: p.source.clone(),
        first_unused: p.first_unused.clone(),
        names: p.names.clone(),
        types: p.types.clone(),
        defs: Vec::new(),
        public: p.public.clone(),
        main: p.main.clone(),
    };
    let S::L(items) = program_s(ctx, &shell) else { unreachable!() };
    drop(shell);
    pr.open_box();
    pr.text("(");
    for (i, it) in items.iter().enumerate() {
        if i > 0 {
            pr.break_hint();
        }
        let is_defs = matches!(it, S::L(v) if matches!(v.first(), Some(S::A(t)) if t == "defs"));
        if !is_defs {
            pr.write(it);
            continue;
        }
        // (defs (d1 d2 ...))
        pr.open_box();
        pr.text("(");
        pr.text("defs");
        pr.break_hint();
        pr.open_box();
        pr.text("(");
        for (k, (id, g)) in p.defs.iter().enumerate() {
            if k > 0 {
                pr.break_hint();
            }
            write_def(&mut pr, ctx, id, g);
        }
        pr.text(")");
        pr.close_box();
        pr.text(")");
        pr.close_box();
    }
    pr.text(")");
    pr.close_box();
    pr.newline();
    pr.finish_stream()
}

/// One definition, as `program_s` prints it, the function body streamed.
fn write_def(pr: &mut Printer, ctx: &Ctx, id: &str, g: &GlobDef) {
    match g {
        GlobDef::Fun(FunDef::Internal(f)) => {
            // (gfun id (internal (fn ret cc params vars body)))
            let open = |pr: &mut Printer, tag: &str| {
                pr.open_box();
                pr.text("(");
                pr.text(tag);
            };
            let close = |pr: &mut Printer| {
                pr.text(")");
                pr.close_box();
            };
            open(pr, "gfun");
            pr.break_hint();
            pr.write(&ctx.id(id));
            pr.break_hint();
            open(pr, "internal");
            pr.break_hint();
            open(pr, "fn");
            for item in [
                typ_s(ctx, &f.ret),
                cc_s(&f.cc),
                list(f.params.iter().map(|(n, t)| list(vec![ctx.id(n), typ_s(ctx, t)])).collect()),
                list(f.vars.iter().map(|(n, t)| list(vec![ctx.id(n), typ_s(ctx, t)])).collect()),
            ] {
                pr.break_hint();
                pr.write(&item);
            }
            pr.break_hint();
            write_stmt(pr, ctx, &f.body);
            close(pr);
            close(pr);
            close(pr);
        }
        _ => pr.write(&def_s(ctx, id, g)),
    }
}

/// A statement as `stmt_s` prints it, the right spine of a sequence
/// streamed iteratively.
fn write_stmt(pr: &mut Printer, ctx: &Ctx, s: &Stmt) {
    let mut s = s;
    let mut open = 0usize;
    while let Stmt::Seq(x, y) = s {
        pr.open_box();
        pr.text("(");
        pr.text("seq");
        pr.break_hint();
        write_stmt(pr, ctx, x);
        pr.break_hint();
        open += 1;
        s = y;
    }
    pr.write(&stmt_s(ctx, s));
    for _ in 0..open {
        pr.text(")");
        pr.close_box();
    }
}

#[cfg(test)]
mod fmt_tests {
    use super::*;

    fn nest(n: i32) -> S {
        let attr = l(vec![a("attr"), a("f"), a("none")]);
        if n == 0 {
            l(vec![
                a("var"),
                a("97949382539"),
                l(vec![
                    a("array"),
                    l(vec![a("int"), a("I8"), a("unsigned"), attr.clone()]),
                    a("64"),
                    attr,
                ]),
            ])
        } else {
            l(vec![a(format!("s{}", n)), a("97949382539"), nest(n - 1)])
        }
    }

    #[test]
    fn shallow_nest_golden() {
        // The OCaml Format layout of the same tree that the exporter's
        // printer produces (margin 100, hv boxes).
        let mut pr = Printer::new();
        pr.write(&nest(3));
        let out = pr.finish();
        let expected = "\
(s3
 97949382539
 (s2
  97949382539
  (s1 97949382539 (var 97949382539 (array (int I8 unsigned (attr f none)) 64 (attr f none))))))";
        assert_eq!(out.trim_end_matches('\n'), expected);
    }

    #[test]
    fn deep_nest_stays_within_margin() {
        // Format indents each box by 1, but the indentation is capped
        // at pp_max_indent = 100 - 32 = 68 columns, so deep nesting
        // closes on a single 100-column last line.
        let mut pr = Printer::new();
        pr.write(&nest(400));
        let out = pr.finish();
        let lines: Vec<&str> = out.lines().collect();
        // The margin applies at box breaks; a run of closing
        // parentheses on the final line is not a break point.
        assert!(lines.iter().all(|l| {
            let body = l.trim_end_matches(')');
            body.len() <= 100
        }));
        let max_indent = lines
            .iter()
            .map(|l| l.len() - l.trim_start().len())
            .max()
            .unwrap();
        assert_eq!(max_indent, 68);
    }
}

/// C2C's conversion of `EUnop(Oplus, e)`: `e` (the `Expr::Plus` markers
/// are dropped once StructPassing has run).
pub fn strip_plus_expr(e: &mut Expr) {
    if let Expr::Plus(_) = e {
        let Expr::Plus(inner) = std::mem::replace(e, Expr::Val(Value::Undef, Type::Void(VQ::default()))) else { unreachable!() };
        *e = *inner;
        strip_plus_expr(e);
        return;
    }
    match e {
        Expr::Val(..) | Expr::Var(..) | Expr::SizeOf(..) | Expr::AlignOf(..) | Expr::Loc(..) => {}
        Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _) | Expr::AddrOf(a, _) | Expr::UnOp(_, a, _)
        | Expr::Cast(a, _) | Expr::PostIncr(_, a, _) | Expr::Paren(a, _, _) => strip_plus_expr(a),
        Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _) | Expr::Assign(a, b, _)
        | Expr::AssignOp(_, a, b, _, _) | Expr::Comma(a, b, _) => {
            strip_plus_expr(a);
            strip_plus_expr(b);
        }
        Expr::Cond(a, b, c, _) => {
            strip_plus_expr(a);
            strip_plus_expr(b);
            strip_plus_expr(c);
        }
        Expr::Call(f, args, _) => {
            strip_plus_expr(f);
            args.iter_mut().for_each(strip_plus_expr);
        }
        Expr::Builtin(_, _, args, _) => args.iter_mut().for_each(strip_plus_expr),
        Expr::Plus(_) => unreachable!(),
    }
}

pub fn strip_plus_stmt(s: &mut Stmt) {
    match s {
        Stmt::Skip | Stmt::Break | Stmt::Continue | Stmt::Goto(_) | Stmt::Return(None) => {}
        Stmt::Do(e) | Stmt::Return(Some(e)) => strip_plus_expr(e),
        Stmt::Seq(a, b) => {
            strip_plus_stmt(a);
            strip_plus_stmt(b);
        }
        Stmt::If(e, a, b) => {
            strip_plus_expr(e);
            strip_plus_stmt(a);
            strip_plus_stmt(b);
        }
        Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
            strip_plus_expr(e);
            strip_plus_stmt(a);
        }
        Stmt::For(a, e, b, c) => {
            strip_plus_stmt(a);
            strip_plus_expr(e);
            strip_plus_stmt(b);
            strip_plus_stmt(c);
        }
        Stmt::Switch(e, cs) => {
            strip_plus_expr(e);
            cs.iter_mut().for_each(|(_, x)| strip_plus_stmt(x));
        }
        Stmt::Label(_, x) | Stmt::Case(_, x) | Stmt::Default(x) => strip_plus_stmt(x),
    }
}
