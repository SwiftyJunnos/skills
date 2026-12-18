// SPDX-License-Identifier: LGPL-2.1-or-later
// Copyright (c) Institut National de Recherche en Informatique et en Automatique
// (INRIA): the CompCert 3.17 sources this file is ported from.
// Copyright (c) 2026 Meta Platforms, Inc. and affiliates: the Rust port.
//
// MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file is a Rust port
// of `cparser/pre_parser.mly`, `cparser/Elab.ml`, `cparser/Cutil.ml`,
// `cparser/Cleanup.ml`, `cparser/Unblock.ml`, `cparser/SwitchNorm.ml`,
// `cparser/StructPassing.ml` and `cfrontend/C2C.ml` of CompCert 3.17, written
// for csyntax2sexp-rs and changed since 2026-11-23 (the date of each change:
// the version history of the development repository). It is distributed solely
// under LGPL-2.1-or-later (the GNU Lesser General Public License, version 2.1
// or, at your option, any later version); the INRIA Non-Commercial License
// Agreement named in CompCert's original notices does not apply.

//! Parser + elaborator: preprocessed C -> the `Csyntax` program of
//! `crate::ast`.  This is a port, to Rust, of the LGPL front end linked
//! into `csyntax2sexp-lgpl`: `cparser/Lexer.mll` (via `lexer.rs`),
//! `cparser/pre_parser.mly`, `cparser/Elab.ml`, `cparser/Cutil.ml`,
//! `cparser/Cleanup.ml` (unused static removal), `cparser/Unblock.ml` /
//! `SwitchNorm.ml` / `StructPassing.ml` (as they affect the printed AST),
//! `cfrontend/C2C.ml` (patched copy in `tools/lgpl-exporter/`) and
//! `tools/lgpl-exporter/CInitData.ml`.  The passes are fused into one
//! elaborating parser, which is legitimate because the printed result
//! only depends on the elaborated, cleaned-up program.

use crate::ast::*;
use crate::big::BigInt;
pub use crate::init::{Desig, EInit};
use crate::init::{cl_order_init, cl_order_raw, ClSess};
use crate::lexer::{CharKind, FloatKind, IntSuffix, Lexer, Tok};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub struct PErr {
    pub msg: String,
    pub line: u32,
    pub file: String,
}
impl PErr {
    pub fn render(&self) -> String {
        format!("{}:{}: error: {}", self.file, self.line, self.msg)
    }
}

pub struct Options {
    pub canonical_idents: bool,
    pub malloc_may_fail: bool,
    pub native_calls: bool,
    pub flongdouble: bool,
    pub fstruct_passing: bool,
    pub fvararg_calls: bool,
    pub funprototyped: bool,
    pub funstructured_switch: bool,
    pub fpacked_structs: bool,
    pub finline_asm: bool,
}

// ---------- type helpers (Ctypes/Cutil, x86_64) ----------

pub fn t_void() -> Type {
    Type::Void(VQ::default())
}
pub fn t_int(sz: IntSize, sg: Sign) -> Type {
    Type::Int(sz, sg, Attr::none())
}
pub fn t_char() -> Type {
    t_int(IntSize::I8, Sign::Signed)
}
pub fn t_schar() -> Type {
    t_int(IntSize::I8, Sign::Signed)
}
pub fn t_uchar() -> Type {
    t_int(IntSize::I8, Sign::Unsigned)
}
pub fn t_short() -> Type {
    t_int(IntSize::I16, Sign::Signed)
}
pub fn t_ushort() -> Type {
    t_int(IntSize::I16, Sign::Unsigned)
}
pub fn t_int32() -> Type {
    t_int(IntSize::I32, Sign::Signed)
}
pub fn t_uint() -> Type {
    t_int(IntSize::I32, Sign::Unsigned)
}
pub fn t_bool() -> Type {
    t_int(IntSize::IBool, Sign::Unsigned)
}
pub fn t_long(sg: Sign) -> Type {
    Type::Long(sg, Attr::none())
}
pub fn t_float() -> Type {
    Type::Float(FloatSize::F32, Attr::none())
}
pub fn t_double() -> Type {
    Type::Float(FloatSize::F64, Attr::none())
}
pub fn t_ptr(t: Type) -> Type {
    Type::Ptr(Box::new(t), Attr::none())
}
/// The type of a character constant or of the elements of a wide
/// string literal of kind `k` (`int`, `char16_t`, `char32_t`).
pub fn char_kind_type(k: CharKind) -> Type {
    match k {
        CharKind::Int => t_int32(),
        CharKind::UShort => t_ushort(),
        CharKind::UInt => t_uint(),
    }
}

pub fn t_size() -> Type {
    t_long(Sign::Unsigned)
}

pub fn is_integer(t: &Type) -> bool {
    matches!(t, Type::Int(..) | Type::Long(..))
}
pub fn is_float_ty(t: &Type) -> bool {
    matches!(t, Type::Float(..))
}
pub fn is_ptr(t: &Type) -> bool {
    matches!(t, Type::Ptr(..) | Type::Array(..) | Type::Fun(..))
}
pub fn is_scalar(t: &Type) -> bool {
    is_integer(t) || is_float_ty(t) || is_ptr(t)
}

/// The usual unary conversions (Cutil.unary_conversion, Cutil.ml
/// 894-912): arrays and functions decay to pointers, the small integer
/// types are promoted to `int`, and integer, float and pointer types
/// lose their qualifiers; other types (composites) are unchanged.
pub fn unary_conversion(t: &Type) -> Type {
    match t {
        Type::Array(el, _, _) => Type::Ptr(el.clone(), Attr::none()),
        Type::Fun(..) => Type::Ptr(Box::new(t.clone()), Attr::none()),
        Type::Int(..) | Type::Long(..) | Type::Float(..) => promote(t),
        Type::Ptr(..) => t.noattr(),
        _ => t.clone(),
    }
}

/// Default argument conversion (Cutil.default_argument_conversion,
/// Cutil.ml 970-973): the unary conversions, then `float` becomes
/// `double`.
pub fn default_argument_conversion(t: &Type) -> Type {
    match unary_conversion(t) {
        Type::Float(FloatSize::F32, a) => Type::Float(FloatSize::F64, a),
        t => t,
    }
}

/// integer promotion (Cutil.unary_conversion / promotion; the
/// `Ctyping` result types it stands for carry no attributes:
/// `noattr` in `type_unop`, `binarith_type`, `type_shift`)
pub fn promote(t: &Type) -> Type {
    match t {
        Type::Int(sz, g, _) => match sz {
            IntSize::I8 | IntSize::I16 | IntSize::IBool => t_int32(),
            _ => Type::Int(*sz, *g, Attr::none()),
        },
        Type::Long(..) | Type::Float(..) => t.noattr(),
        _ => t.clone(),
    }
}

fn int_rank(t: &Type) -> i32 {
    match t {
        Type::Int(IntSize::IBool, _, _) => 1,
        Type::Int(IntSize::I8, _, _) => 2,
        Type::Int(IntSize::I16, _, _) => 3,
        Type::Int(IntSize::I32, _, _) => 4,
        Type::Long(..) => 5,
        _ => 0,
    }
}
fn is_unsigned(t: &Type) -> bool {
    matches!(t, Type::Int(_, Sign::Unsigned, _) | Type::Long(Sign::Unsigned, _))
}

/// usual arithmetic conversion result type (types only; operands are
/// printed unchanged by ExportSexp, the conversion lives in the type).
pub fn usual_type(a: &Type, b: &Type) -> Type {
    // the Elab kinds (`Attr::ekind`): `long double` and `long long`
    // dominate `double` and `long` (Cutil.binary_conversion)
    let fk = |t: &Type| matches!(t, Type::Float(FloatSize::F64, x) if x.ekind);
    let lk = |t: &Type| matches!(t, Type::Long(_, x) if x.ekind);
    let r = usual_type_kindless(a, b);
    let k = match r {
        Type::Float(FloatSize::F64, _) => fk(a) || fk(b),
        Type::Long(..) => lk(a) || lk(b),
        _ => false,
    };
    if k { r.with_kind() } else { r }
}

fn usual_type_kindless(a: &Type, b: &Type) -> Type {
    if matches!(a, Type::Float(FloatSize::F64, _)) || matches!(b, Type::Float(FloatSize::F64, _)) {
        return t_double();
    }
    if matches!(a, Type::Float(FloatSize::F32, _)) || matches!(b, Type::Float(FloatSize::F32, _)) {
        return t_float();
    }
    if is_ptr(a) {
        return if is_ptr(b) { t_long(Sign::Signed) } else { ptr_base_type(a) };
    }
    if is_ptr(b) {
        return ptr_base_type(b);
    }
    let a = promote(a);
    let b = promote(b);
    if a == b {
        return a;
    }
    let (ra, rb) = (int_rank(&a), int_rank(&b));
    if is_unsigned(&a) == is_unsigned(&b) {
        return if ra >= rb { a } else { b };
    }
    let (u, s) = if is_unsigned(&a) { (a, b) } else { (b, a) };
    if int_rank(&u) >= int_rank(&s) {
        u
    } else if matches!(s, Type::Long(..)) {
        // long can represent all unsigned int values
        if matches!(u, Type::Int(..)) {
            s
        } else {
            t_long(Sign::Unsigned)
        }
    } else {
        t_long(Sign::Unsigned)
    }
}

/// The result type of pointer arithmetic (`Ctyping.type_binop`:
/// `Tpointer ty noattr`, `ty` the pointed-to type, qualifiers kept).
pub fn ptr_base_type(t: &Type) -> Type {
    match t {
        Type::Fun(..) => t.clone(),
        Type::Array(el, _, _) => Type::Ptr(el.clone(), Attr::none()),
        Type::Ptr(..) => t.noattr(),
        _ => t.clone(),
    }
}

/// Ctypes.signature_of_type for one type (xty)
pub fn xty_of(t: &Type) -> Xty {
    match t {
        Type::Void(_) => Xty::Xvoid,
        Type::Int(IntSize::IBool, _, _) => Xty::XBool,
        Type::Int(IntSize::I8, Sign::Signed, _) => Xty::XInt8Signed,
        Type::Int(IntSize::I8, Sign::Unsigned, _) => Xty::XInt8Unsigned,
        Type::Int(IntSize::I16, Sign::Signed, _) => Xty::XInt16Signed,
        Type::Int(IntSize::I16, Sign::Unsigned, _) => Xty::XInt16Unsigned,
        Type::Int(IntSize::I32, _, _) => Xty::XInt,
        Type::Long(..) => Xty::XLong,
        Type::Float(FloatSize::F64, _) => Xty::XFloat,
        Type::Float(FloatSize::F32, _) => Xty::XSingle,
        Type::Ptr(..) | Type::Array(..) | Type::Fun(..) => Xty::XPtr,
        Type::Struct(..) | Type::Union(..) => Xty::XPtr,
    }
}
pub fn signature_of(args: &[Type], res: &Type, cc: &CallConv) -> Signature {
    Signature {
        args: args.iter().map(xty_of).collect(),
        res: xty_of(res),
        cc: cc.clone(),
    }
}
pub fn bty_of(t: &Type) -> Bty {
    match t {
        Type::Int(IntSize::I32, _, _) | Type::Int(..) => Bty::TInt,
        Type::Long(..) => Bty::TLong,
        Type::Float(FloatSize::F64, _) => Bty::TFloat,
        Type::Float(FloatSize::F32, _) => Bty::TSingle,
        // Ctypes.typ_of_type: AST.Tptr, which is Tlong on x86-64
        Type::Ptr(..) | Type::Array(..) | Type::Fun(..) | Type::Struct(..) | Type::Union(..) => {
            Bty::TLong
        }
        Type::Void(_) => Bty::TInt,
    }
}

// ---------- composites: layout (Ctypes.layout_struct/union) ----------

/// Elab's `composite_info` of a composite (see `Parser::elab_ci`).
#[derive(Clone, Debug)]
pub struct ElabCi {
    pub size: Option<i128>,
    pub align: Option<i128>,
    /// `alignas_attribute ci_attr`.
    pub attr_align: i128,
    /// The byte offsets of the non-bit-field members of a struct.
    pub offsets: Vec<(String, i128)>,
}

#[derive(Clone, Debug)]
pub struct CompInfo {
    pub def: Composite,
    pub size: i128,
    pub align: i128,
    pub offsets: Vec<(String, i128, Option<(IntSize, Sign, i128, i128)>)>, // name, byte ofs, bitfield (sz,sg,bitpos,width)
    pub complete: bool,
}

/// `Ctypes.align_attr`: the alignment of an attribute, else `al`.
fn align_attr(a: &Attr, al: i128) -> i128 {
    match a.alignas {
        Some(l) => 1i128 << l,
        None => al,
    }
}

fn align_up(v: i128, a: i128) -> i128 {
    if a <= 1 {
        v
    } else {
        (v + a - 1) / a * a
    }
}

pub fn sizeof_ty(p: &Parser, t: &Type) -> Result<i128, PErr> {
    p.sizeof(t)
}
pub fn alignof_ty(p: &Parser, t: &Type) -> Result<i128, PErr> {
    p.alignof(t)
}

impl CompInfo {
    pub fn member(&self, name: &str) -> Option<&(String, i128, Option<(IntSize, Sign, i128, i128)>)> {
        self.offsets.iter().find(|(n, _, _)| n == name)
    }
    pub fn member_type(&self, name: &str) -> Option<Type> {
        self.def.members.iter().find_map(|m| match m {
            Member::Plain(n, t) if n == name => Some(t.clone()),
            Member::Bitfield(n, sz, sg, at, w, _) if n == name => {
                // Ctypes.type_member: a bitfield narrower than its
                // carrier reads back as a signed value
                let bits = match sz {
                    IntSize::I8 => 8,
                    IntSize::I16 => 16,
                    IntSize::I32 => 32,
                    IntSize::IBool => 1,
                };
                let sg = if w.to_i128().unwrap_or(0) < bits {
                    Sign::Signed
                } else {
                    *sg
                };
                Some(Type::Int(*sz, sg, at.clone()))
            }
            _ => None,
        })
    }
}

// ---------- raw expressions (pre-elaboration, inside one expression) ---

#[derive(Clone, Debug)]
pub enum Raw {
    /// A string literal Elab rejects when it elaborates it (the error).
    BadStr(String),
    /// An identifier, with the index of its token: Elab looks it up
    /// when it reaches it, so an enumerator declared later in the same
    /// expression does not bind it (`lookup_pos`).
    Ident(String, u32),
    Int(BigInt, IntSuffix),
    Float(f64, FloatKind),
    Char(BigInt, CharKind),
    Str(Vec<u8>),
    WideStr(Vec<u32>, CharKind),
    Unary(String, Box<Raw>),
    Post(String, Box<Raw>),
    Bin(String, Box<Raw>, Box<Raw>),
    Tern(Box<Raw>, Box<Raw>, Box<Raw>),
    Assign(Option<String>, Box<Raw>, Box<Raw>),
    Call(Box<Raw>, Vec<Raw>),
    Cast(Type, Box<Raw>),
    SizeofTy(Type),
    SizeofEx(Box<Raw>),
    AlignofTy(Type),
    Index(Box<Raw>, Box<Raw>),
    Member(Box<Raw>, String, bool),
    Comma(Box<Raw>, Box<Raw>),
    /// A compound literal `(ty){ init }` (Elab's `ECompound`): its type
    /// (an unsized array completed from the initializer), its
    /// initializer, and a unique number (`Parser::cl_uid`).
    Compound(Type, Box<EInit>, usize),
}

// ---------- globals collected during parsing --------------------------

#[derive(Clone, Debug)]
pub enum RawInit {
    Single(Raw),
    /// A brace-enclosed list: each item with its designation (empty
    /// when there is none).
    List(Vec<(Vec<Desig>, RawInit)>),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Storage {
    Default,
    Extern,
    Static,
    Typedef,
    Auto,
}

#[derive(Clone)]
pub struct FunData {
    pub params: Vec<(String, Type)>,
    pub vars: Vec<(String, Type)>,
    pub body: Stmt,
    pub ret: Type,
    pub cc: CallConv,
}

#[derive(Clone)]
pub enum GlobKind {
    FunDef(FunData),
    FunDecl,
    Var(Option<EInit>, Type),
}

#[derive(Clone)]
pub struct Glob {
    pub name: String,
    pub ty: Type,
    pub storage: Storage,
    pub kind: GlobKind,
    pub inline: bool,
    pub line: u32,
    pub readonly: bool,
}

pub struct StringLit {
    pub name: String,
    pub bytes: Vec<u8>, // without the trailing NUL
}

/// One declaration event of the C program, in Elab emission order,
/// recorded for the Cleanup+Rename simulation.
#[derive(Clone, Debug)]
pub enum RnEvent {
    /// `Gdecl`: global variable/function declaration, hoisted
    /// static/extern local, or `__func__`.
    Decl { id: usize, sto: Storage, is_fun: bool },
    /// `Gfundef` (params/locals are the post-StructPassing lists).
    FunDef { id: usize, sto: Storage, inline: bool, params: Vec<usize>, locals: Vec<usize> },
    /// `Gtypedef`.
    Typedef { id: usize },
    /// `Gcompositedecl` (a definition is not an event: it renames by
    /// identity only).
    CompositeDecl { id: usize },
    /// `Genumdef`: tag and enumerator identities, in order.
    EnumDef { tag: usize, consts: Vec<usize> },
}

/// Base-name encoder for identifiers: every renamed-relevant
/// identifier is carried through the AST as `\u{1}I<id>` and becomes
/// the printed name only after the Rename simulation.
pub fn id_str(id: usize) -> String {
    format!("\u{1}I{}", id)
}

/// Decode an identifier produced by [id_str].
pub fn id_of(s: &str) -> Option<usize> {
    s.strip_prefix("\u{1}I")?.parse().ok()
}

/// The keywords of CompCert's lexer (Lexer.mll `lexicon`): never an
/// identifier.
pub const KEYWORDS: &[&str] = &[
    "_Alignas", "_Alignof", "_Bool", "_Generic", "_Complex", "_Float16", "_Imaginary",
    "_Static_assert", "__alignof", "__alignof__", "__asm", "__asm__", "__attribute",
    "__attribute__", "__builtin_va_arg", "__builtin_offsetof", "__const", "__const__",
    "__inline", "__inline__", "__packed__", "__restrict", "__restrict__", "__signed",
    "__signed__", "__volatile", "__volatile__", "asm", "auto", "break", "case", "char",
    "const", "continue", "default", "do", "double", "else", "enum", "extern", "float", "for",
    "goto", "if", "inline", "_Noreturn", "int", "long", "register", "restrict", "return",
    "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
    "unsigned", "void", "volatile", "while", "__extension__",
];

pub fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

pub struct EnvMark {
    tags: usize,
    enums: HashSet<String>,
    vars: HashSet<String>,
}

pub struct Parser {
    /// Elaborating only for a type that C2C takes from Elab's `etyp`
    /// (the operand of `sizeof`): conditional expressions get Elab's
    /// type instead of Ctyping's (see `elab_cond_type`).
    pub elab_typing: bool,
    pub toks: Vec<(Tok, u32, String)>,
    pub pos: usize,
    pub opts: std::rc::Rc<Options>,
    pub typedefs: HashMap<String, Type>,
    pub composites: HashMap<String, CompInfo>,
    /// Elab's view of each composite (`Env.composite_info`, computed by
    /// `Cutil.composite_info_def` before PackedStructs): what Elab's
    /// constant folding uses (`offsetof`, and `sizeof`/`_Alignof` in
    /// integer constant expressions).
    pub elab_ci: HashMap<String, ElabCi>,
    /// The same after PackedStructs (`composite_info_def` of the
    /// transformed definition, in PackedStructs' environment), for the
    /// packed structs; the others are as in `elab_ci`.
    pub elab_ci_ps: HashMap<String, ElabCi>,
    pub comp_order: Vec<String>,
    pub enum_consts: Vec<HashMap<String, (BigInt, usize)>>,
    pub globals: Vec<Glob>,
    pub global_types: HashMap<String, (Type, Storage)>,
    /// Builtins (`Env.initial`, entered by `Env.set_builtins`) and C2C's
    /// helper functions that no file-scope declaration has redeclared
    /// yet.  They are not in Elab's `top_environment` (Elab.ml 80, 111),
    /// so the first file-scope declaration of such a name is not
    /// combined with the builtin's type: it is a fresh identifier that
    /// shadows the builtin (Elab.enter_or_refine_ident_base, Elab.ml
    /// 235-241).
    pub predeclared: HashSet<String>,
    /// The builtin functions (Env.is_builtin: bound in `Env.initial`).
    pub builtin_names: HashSet<String>,
    /// Identifiers of Elab's `top_environment` that the file scope does
    /// not see: block-scope declarations with linkage and implicit
    /// declarations, entered in the block's scope but emitted as
    /// globals (`emit_elab`, Elab.ml 100-107).  A later file-scope
    /// declaration is combined with them.
    pub top_extra: HashMap<String, (Type, Storage)>,
    /// The `section` attributes of each file-scope name, over its
    /// declarations (Sections.get_attr_section on the variable's type or
    /// the function's attributes, C2C.ml 1185, 1265).
    pub sections_of: HashMap<String, Vec<Option<Vec<u8>>>>,
    pub strings: Vec<StringLit>,
    pub string_map: HashMap<Vec<u8>, String>,
    pub wstrings: Vec<(String, Vec<u32>, CharKind)>,
    pub wstring_map: HashMap<(Vec<u32>, CharKind), String>,
    string_num: usize,
    // per-function state
    pub scopes: Vec<HashMap<String, (String, Type)>>,
    pub cur_vars: Vec<(String, Type)>,
    pub cur_ret: Type,
    /// Elab's `ctx_vararg`: inside the body of a variadic function.
    pub cur_vararg: bool,
    /// Block-scope `extern` declarations, by block identity: Elab allows
    /// a redeclaration in the same block only between two of them.
    pub local_externs: HashSet<(u64, String)>,
    /// Block-scope typedef names, by block identity.
    pub local_typedefs: HashSet<(u64, String)>,
    /// Elab's statement checks: enclosing loops, the case values and
    /// `default` of the enclosing switches, the labels and `goto`
    /// targets of the function, a declaration in a `for` initializer.
    pub loop_depth: usize,
    pub switch_cases: Vec<(HashSet<BigInt>, bool)>,
    pub cur_labels: HashSet<String>,
    pub cur_gotos: Vec<String>,
    pub in_for_init: bool,
    /// The `register` locals of the function (encoded names).
    pub register_vars: HashSet<String>,
    /// Index in `scopes` of the parameter scope of the function being
    /// elaborated: its body's outermost block shares it (C11 6.2.1p4).
    pub param_scope: usize,
    pub referenced: HashSet<String>,
    pub switch_label_counter: i64,
    /// SwitchNorm's `new_label` counter (the final `@N` names).
    pub switch_label_final: i64,
    /// The function being defined, when no declaration preceded it.
    pub cur_fundef_fresh: Option<String>,
    /// The provisional labels of each unstructured switch: first, end.
    pub switch_ranges: HashMap<i64, i64>,
    pub switch_ctx: u32,
    pub cur_statics: Vec<Glob>,
    /// Inside the declarator of a prototype parameter (where an array
    /// declarator may carry type qualifiers, C11 6.7.6.3p7).
    pub in_param_decl: bool,
    pub case_ty_stack: Vec<Type>,
    pub cur_function: String,
    pub cur_func_name: String,
    pub cur_uses_func: bool,
    /// The current function body has an `asm` statement.
    pub cur_has_asm: bool,
    /// The top-level `#pragma` lines, in order, with their line.
    /// (text, line, number of globals emitted before it).
    pub pragmas: Vec<(String, u32, usize)>,
    /// Functions with an `asm` statement: C2C rejects them if they
    /// survive Cleanup (csyntax2sexp-lgpl's `convertAsm`).
    pub asm_funs: HashSet<String>,
    /// Function declarations Cleanup keeps although unused: a typedef
    /// name gives the function type (`visible_decl` sees `TNamed`).
    pub visible_fun_decls: HashSet<String>,
    pub kept_func_count: usize,
    /// Env.gensym: stamp counter of Elab's fresh_ident.  Starts at 92
    /// (the builtin environment: 1 typedef + 37 functions, each 1 for
    /// the name and 1 per unnamed parameter).  Used only for the
    /// printed names of anonymous composites (`_<stamp>`, Rename).
    pub gensym: i64,
    /// Enumerator values by enum tag identifier, and the typedef names
    /// that stand for an enumeration type: for the signedness of
    /// enum-typed bitfields (`C2C.convertTyp ?bitwidth`).
    pub enum_members: HashMap<usize, Vec<BigInt>>,
    pub typedef_enum: HashMap<String, usize>,
    /// The bindings a block-scope typedef hides, restored when its
    /// scope ends: (scope, name, typedef, identifier, enumeration).
    typedef_shadow: Vec<(u64, String, Option<Type>, Option<usize>, Option<usize>)>,
    /// Identifier identities for the Rename simulation: base names by
    /// id, and the declaration events in Elab emission order.
    pub id_base: Vec<String>,
    pub events: Vec<RnEvent>,
    /// File-scope name -> identifier (Elab's refined globals).
    pub global_ids: HashMap<String, usize>,
    /// Typedef name -> identifier of its latest definition.
    pub typedef_ids: HashMap<String, usize>,
    /// Composite tag bindings, innermost last: (block identity, tag,
    /// identifier).  Elab's tags are block-scoped (`Env.enter_composite`
    /// gives a fresh identity per declaration in a new scope); the
    /// bindings of a block are dropped when it is left.
    pub tag_bind: Vec<(u64, String, usize)>,
    /// The tags bound in the last parameter list parsed, and those of
    /// the function definition being parsed.
    pub last_proto_tags: Vec<(String, usize)>,
    pub fun_proto_tags: Vec<(String, usize)>,
    /// File-scope identifiers whose `top_environment` type a block-scope
    /// declaration refined (Elab.emit_elab): the next file-scope
    /// declaration combines with it.
    pub top_refined: HashMap<String, Type>,
    /// The storage `top_environment` holds for such an identifier
    /// (`combine_toplevel_definitions` of the block-scope declaration).
    pub top_sto: HashMap<String, Storage>,
    pub last_proto_enums: HashMap<String, (BigInt, usize)>,
    pub fun_proto_enums: HashMap<String, (BigInt, usize)>,
    /// The lexer's typedef-name context (Lexer.mll `types_context`): one
    /// set of the identifiers that are typedef names, which
    /// `declare_varname` / `declare_typename` (pre_parser.mly) update
    /// right after each declarator, enumerator and parameter, and which
    /// `save_context` restores at the end of each block, statement and
    /// parameter list.  Restored through an undo log: (name, was a
    /// typedef name before the change); a mark per scope.
    pub tyctx: HashSet<String>,
    /// Parsing the declarator of a variable (`init_declarator`): its
    /// name enters the lexer's context before its attributes.
    pub declare_before_attrs: bool,
    /// The token index of each enumerator (by identifier), and that of
    /// the identifier being looked up: an enumerator declared after the
    /// identifier (later in the same expression) does not bind it.
    pub enum_decl_pos: HashMap<usize, u32>,
    /// Enumerators of an initializer element that Elab drops after the
    /// element (`elab_list`): still visible, by position, to the element
    /// itself when it is elaborated (level, name, value, identifier,
    /// token index where the element ends).
    ghost_enums: Vec<(usize, String, BigInt, usize, u32)>,
    pub lookup_pos: std::cell::Cell<u32>,
    /// Every enumerator entered: (scope level, name, the binding it
    /// replaced), so that the bindings an expression whose environment
    /// Elab drops can be undone (`enum_drop`).
    enum_log: Vec<(usize, String, Option<(BigInt, usize)>)>,
    tyctx_log: Vec<(String, bool)>,
    tyctx_marks: Vec<usize>,
    /// The final context changes of the last parameter list parsed, of
    /// the one attached to the declarator's identifier (`Decl_fun ctx`),
    /// and of the function definition being parsed: its body is parsed
    /// in that context.
    last_params_tyops: Vec<(String, bool)>,
    pub ident_proto_tyops: Option<Vec<(String, bool)>>,
    pub fun_proto_tyops: Vec<(String, bool)>,
    /// Inside a parameter list (its own scope).
    pub proto_depth: u32,
    /// The parameter scope of the function being defined and the scope
    /// of its body's outermost block (0: none).
    pub fn_param_sid: u64,
    pub fn_body_sid: u64,
    /// Anonymous composites and enumerations, named `_<stamp>`, with
    /// their stamp: a function definition's name takes its stamp before
    /// the declarator (`elab_fundef_name`), so those of the declarator
    /// shift by one.
    pub anon_stamped: Vec<(usize, i64)>,
    /// Enum tag name -> tag identifier (latest definition).
    /// References (by identifier) recorded per owner identifier, for
    /// Cleanup's saturation.
    pub refs_of: HashMap<usize, HashSet<usize>>,
    /// References seen outside any attribution context, buffered
    /// until the owning declaration is known.
    pub pending_refs: Vec<usize>,
    /// Stack of owner identifiers for reference attribution.
    pub ctx_stack: Vec<usize>,
    /// What the `case` labels of each function name (Cleanup).
    pub case_refs: HashMap<usize, HashSet<usize>>,
    /// C2C rewrites calls by the callee's name after Rename: a block-scope
    /// identifier (local, parameter, static local) named like a
    /// rewritten function keeps its name only if Rename leaves it.  The
    /// calls through such identifiers (identity, name, rewritten), and
    /// the bindings not to rewrite (a second pass, decided by Rename).
    /// A binding is keyed by the token position where its identity was
    /// made and its name (`id_tok`): identities themselves shift between
    /// the passes (a rewritten call makes no StructPassing temporary).
    pub name_rewrite_log: Vec<(usize, String, bool)>,
    pub no_rewrite_ids: HashSet<(usize, String)>,
    /// The bindings to add to and to remove from `no_rewrite_ids`.
    pub rerun_no_rewrite: Option<(Vec<(usize, String)>, Vec<(usize, String)>)>,
    /// The token position at which each identity was made.
    pub id_tok: Vec<usize>,
    /// Identifiers of the locals of the function being built, in
    /// `fd_locals` order.
    pub cur_var_ids: Vec<usize>,
    /// Scope identity at which each composite was completed (by
    /// encoded name), for Elab's same-scope redefinition error.
    pub comp_def_depth: HashMap<String, u64>,
    /// Block-identity stack (global scope = 0) and its counter.
    pub scope_ids: Vec<u64>,
    /// The first identifier created in each scope of `scope_ids`
    /// (`Env.new_scope`: `env_scope = !gensym + 1`).
    scope_start: Vec<usize>,
    pub next_scope_id: u64,
    /// Members declared with an incomplete array type (flexible array
    /// members, Elab's `TArray(_, None, _)`), by (composite, member).
    pub flex_members: HashSet<(String, String)>,
    cur_flex: Vec<String>,
    /// Composites defined without a tag (Cutil.is_anonymous_composite).
    pub untagged_comps: HashSet<String>,
    /// The composite (and its attributes after `struct`/`union`) or
    /// enum defined by the last `parse_composite` / `parse_enum`.
    last_comp_def: Option<(String, GAttrs)>,
    last_enum_def: bool,
    last_enum_lead_align: Option<i128>,
    /// The alignment attribute of each enumeration's definition (log2).
    pub enum_ealign: HashMap<usize, u8>,
    /// Errors of PackedStructs / C2C.convertCompositedef, raised only if
    /// the composite survives Cleanup, by composite.
    pub comp_errors: HashMap<String, String>,
    /// Inside the operand of `sizeof`: Elab replaces it by its type
    /// (`ESizeof`), so the identifiers it mentions are no references
    /// for Cleanup.
    pub sizeof_depth: u32,
    /// Inside `__builtin_offsetof`: no references are recorded.
    pub no_refs: u32,
    /// Check the scalar leaves of an initializer while elaborating it
    /// (statics; a local's leaves are checked by `local_initializer`,
    /// once the variable is in scope).
    pub init_leaf_check: bool,
    /// Compound literals (Unblock.process_compound_literal): the next
    /// unique number; the static globals made for those of global and
    /// static initializers (by number: encoded name, type); the current
    /// full expression or declaration (`ClSess`); the stack of
    /// initialization frames (`expand_expr` accumulators: creation
    /// rank, assignments).
    pub cl_uid: usize,
    /// The leaves of each global or static initializer (by encoded
    /// name), elaborated at the declaration (`record_static_init`), and
    /// those `transl_init` is consuming.
    pub init_leaf_exprs: HashMap<String, Vec<Result<Expr, String>>>,
    /// What each initialized global's initializer references, resolved
    /// in the initializer's scope.
    pub init_ref_ids: HashMap<String, HashSet<usize>>,
    /// The composite tags each initialized global's initializer names
    /// (Cleanup), resolved in its scope.
    pub init_tag_names: HashMap<String, HashSet<String>>,
    pub cinit_leaves: Vec<Result<Expr, String>>,
    pub cinit_pos: usize,
    pub cl_globals: HashMap<usize, (String, Type)>,
    pub cl_sess: Option<ClSess>,
    pub cl_frames: Vec<Vec<(usize, Vec<Expr>)>>,
    /// The identifier list of the last K&R function declarator
    /// (`PROTO_OLD`), and, for the function definition being built, the
    /// parameters whose declared type differs from their promoted type
    /// (Elab.elab_KR_function_parameters: index, declared name, type of
    /// the local variable).
    kr_names: Option<Vec<String>>,
    kr_extra: Vec<(usize, String, Type)>,
    kr_params: Option<Vec<(Option<String>, Type)>>,
}

impl Parser {
    pub fn new(text: &[u8], source: &str, opts: std::rc::Rc<Options>) -> Result<Self, PErr> {
        let mut lx = Lexer::new(text, source);
        let toks = lx.tokenize_all().map_err(|e| PErr {
            msg: e.msg,
            line: e.line,
            file: source.to_string(),
        })?;
        Ok(Parser {
            elab_typing: false,
            toks,
            pos: 0,
            opts,
            typedefs: HashMap::new(),
            composites: HashMap::new(),
            elab_ci: HashMap::new(),
            elab_ci_ps: HashMap::new(),
            comp_order: Vec::new(),
            enum_consts: vec![HashMap::new()],
            globals: Vec::new(),
            global_types: HashMap::new(),
            predeclared: HashSet::new(),
            builtin_names: HashSet::new(),
            top_extra: HashMap::new(),
            sections_of: HashMap::new(),
            strings: Vec::new(),
            string_map: HashMap::new(),
            wstrings: Vec::new(),
            wstring_map: HashMap::new(),
            string_num: 0,
            scopes: Vec::new(),
            cur_vars: Vec::new(),
            cur_ret: t_void(),
            cur_vararg: false,
            local_externs: HashSet::new(),
            local_typedefs: HashSet::new(),
            loop_depth: 0,
            switch_cases: Vec::new(),
            cur_labels: HashSet::new(),
            cur_gotos: Vec::new(),
            in_for_init: false,
            register_vars: HashSet::new(),
            param_scope: usize::MAX,
            referenced: HashSet::new(),
            gensym: 92,
            enum_members: HashMap::new(),
            typedef_enum: HashMap::new(),
            typedef_shadow: Vec::new(),
            switch_label_counter: 0,
            switch_label_final: 0,
            cur_fundef_fresh: None,
            switch_ranges: HashMap::new(),
            switch_ctx: 0,
            cur_statics: Vec::new(),
            in_param_decl: false,
            case_ty_stack: Vec::new(),
            cur_function: String::new(),
            cur_func_name: "__func__".to_string(),
            cur_uses_func: false,
            cur_has_asm: false,
            pragmas: Vec::new(),
            asm_funs: HashSet::new(),
            visible_fun_decls: HashSet::new(),
            kept_func_count: 0,
            id_base: Vec::new(),
            events: Vec::new(),
            global_ids: HashMap::new(),
            typedef_ids: HashMap::new(),
            tag_bind: Vec::new(),
            last_proto_tags: Vec::new(),
            fun_proto_tags: Vec::new(),
            top_refined: HashMap::new(),
            top_sto: HashMap::new(),
            last_proto_enums: HashMap::new(),
            fun_proto_enums: HashMap::new(),
            tyctx: HashSet::new(),
            declare_before_attrs: false,
            enum_decl_pos: HashMap::new(),
            ghost_enums: Vec::new(),
            lookup_pos: std::cell::Cell::new(u32::MAX),
            enum_log: Vec::new(),
            tyctx_log: Vec::new(),
            tyctx_marks: Vec::new(),
            last_params_tyops: Vec::new(),
            ident_proto_tyops: None,
            fun_proto_tyops: Vec::new(),
            proto_depth: 0,
            fn_param_sid: 0,
            fn_body_sid: 0,
            anon_stamped: Vec::new(),
            refs_of: HashMap::new(),
            pending_refs: Vec::new(),
            ctx_stack: Vec::new(),
            name_rewrite_log: Vec::new(),
            rerun_no_rewrite: None,
            no_rewrite_ids: HashSet::new(),
            id_tok: Vec::new(),
            case_refs: HashMap::new(),
            cur_var_ids: Vec::new(),
            comp_def_depth: HashMap::new(),
            scope_ids: Vec::new(),
            scope_start: Vec::new(),
            next_scope_id: 1,
            flex_members: HashSet::new(),
            cur_flex: Vec::new(),
            untagged_comps: HashSet::new(),
            last_comp_def: None,
            last_enum_def: false,
            last_enum_lead_align: None,
            enum_ealign: HashMap::new(),
            comp_errors: HashMap::new(),
            sizeof_depth: 0,
            no_refs: 0,
            init_leaf_check: true,
            cl_uid: 0,
            init_leaf_exprs: HashMap::new(),
            init_ref_ids: HashMap::new(),
            init_tag_names: HashMap::new(),
            cinit_leaves: Vec::new(),
            cinit_pos: 0,
            cl_globals: HashMap::new(),
            cl_sess: None,
            cl_frames: Vec::new(),
            kr_names: None,
            kr_extra: Vec::new(),
            kr_params: None,
        })
    }

    /// Allocate a fresh identifier identity with the given base name.
    pub fn new_id(&mut self, base: &str) -> usize {
        self.id_base.push(base.to_string());
        self.id_tok.push(self.pos);
        self.id_base.len() - 1
    }

    /// Elab's top-level storage merge (`combine_toplevel_definitions`):
    /// a `static` first declaration pins the storage to static; an
    /// `extern` first declaration of a function keeps extern.
    /// Elab.combine_toplevel_definitions: "static declaration of '%s'
    /// follows non-static declaration".
    pub fn check_static_follows(&self, name: &str, new_sto: Storage) -> Result<(), PErr> {
        // (block-scope declarations with linkage and implicit
        // declarations are in `top_environment` too)
        match self.global_types.get(name).or_else(|| self.top_extra.get(name)) {
            Some((_, old)) if new_sto == Storage::Static && *old != Storage::Static => Err(self.err(
                format!("static declaration of '{}' follows non-static declaration", name),
            )),
            _ => Ok(()),
        }
    }

    pub fn refine_storage(&mut self, name: &str, new_sto: Storage, is_fn: bool) -> Storage {
        // (a first declaration at block scope, or an implicit one, is in
        // `top_environment` too: `top_extra`)
        let old = self
            .top_sto
            .get(name)
            .copied()
            .or_else(|| self.global_types.get(name).map(|(_, s)| *s))
            .or_else(|| self.top_extra.get(name).map(|(_, s)| *s));
        let merged = match (old, new_sto) {
            (None, s) => s,
            (Some(Storage::Static), _) => Storage::Static,
            (Some(_), Storage::Static) => Storage::Static,
            (Some(Storage::Extern), s) => {
                if is_fn {
                    Storage::Extern
                } else {
                    s
                }
            }
            (Some(Storage::Default), Storage::Extern) => Storage::Extern,
            (Some(o), Storage::Extern) => o,
            (Some(_), s) => s,
        };
        if let Some(e) = self.global_types.get_mut(name) {
            e.1 = merged;
        }
        merged
    }

    /// The identifier of a file-scope name (created on first use).
    pub fn global_id(&mut self, name: &str) -> usize {
        if let Some(&id) = self.global_ids.get(name) {
            return id;
        }
        let id = self.new_id(name);
        self.global_ids.insert(name.to_string(), id);
        id
    }

    /// The file-scope identifier of `name`, if declared.
    pub fn find_global_id(&self, name: &str) -> Option<usize> {
        self.global_ids.get(name).copied()
    }

    /// The global entity an identifier of an initializer refers to, in
    /// the current scope: an enumerator, a block-scope `static` or
    /// `extern`, or a file-scope identifier (Cleanup's references).
    pub fn ident_ref_id(&self, n: &str) -> Option<usize> {
        self.ident_ref_id_at(n, u32::MAX)
    }

    pub fn ident_ref_id_at(&self, n: &str, pos: u32) -> Option<usize> {
        self.lookup_pos.set(pos);
        match self.ordinary_binding(n) {
            Err((_, id)) => Some(id),
            Ok(Some(i)) => {
                let actual = &self.scopes[i].get(n)?.0;
                let id = id_of(actual)?;
                if self.find_global_id(n) == Some(id) || self.cur_statics.iter().any(|g| g.name == *actual) {
                    Some(id)
                } else {
                    None
                }
            }
            Ok(None) => self.find_global_id(n),
        }
    }

    /// Record a use of identifier `id` by the innermost attribution
    /// context (for Cleanup's reference saturation).  Outside any
    /// context (e.g. in a declaration group's specifiers, before the
    /// declarator's name is known) the use is buffered for
    /// [Parser::flush_refs].
    pub fn mark_ref(&mut self, id: usize) {
        if self.no_refs > 0 {
            return;
        }
        match self.ctx_stack.last() {
            Some(&owner) => {
                self.refs_of.entry(owner).or_default().insert(id);
            }
            None => self.pending_refs.push(id),
        }
    }

    /// The references recorded so far (of the current owner, and the
    /// pending ones), to drop those of a declaration that declares no
    /// object: Elab emits its composites globally, referenced by no one.
    fn refs_snapshot(&self) -> (Option<usize>, Option<HashSet<usize>>, usize) {
        let owner = self.ctx_stack.last().copied();
        let set = owner.and_then(|o| self.refs_of.get(&o).cloned());
        (owner, set, self.pending_refs.len())
    }
    fn refs_restore(&mut self, snap: (Option<usize>, Option<HashSet<usize>>, usize)) {
        let (owner, set, n) = snap;
        if let Some(o) = owner {
            match set {
                Some(s) => {
                    self.refs_of.insert(o, s);
                }
                None => {
                    self.refs_of.remove(&o);
                }
            }
        }
        self.pending_refs.truncate(n);
    }

    /// The references recorded since `snap` (of its owner, and the
    /// pending ones).
    fn refs_since(&self, snap: &(Option<usize>, Option<HashSet<usize>>, usize)) -> Vec<usize> {
        let (owner, set, n) = snap;
        let mut out: Vec<usize> = Vec::new();
        if let Some(o) = owner {
            if let Some(cur) = self.refs_of.get(o) {
                out.extend(cur.iter().copied().filter(|i| set.as_ref().map_or(true, |s| !s.contains(i))));
            }
        }
        out.extend(self.pending_refs.iter().skip(*n).copied());
        out
    }

    /// Attribute buffered references to `owner`.
    pub fn flush_refs(&mut self, owner: usize) {
        if self.pending_refs.is_empty() {
            return;
        }
        let pend = std::mem::take(&mut self.pending_refs);
        self.refs_of.entry(owner).or_default().extend(pend);
    }

    /// Enter an attribution context.
    pub fn push_ctx(&mut self, id: usize) {
        self.ctx_stack.push(id);
    }

    /// The identity of the scope at the top of the block stack
    /// (global scope is 0).
    pub fn cur_scope(&self) -> u64 {
        self.scope_ids.last().copied().unwrap_or(0)
    }

    /// Push a fresh block-scope identity.
    pub fn enter_scope(&mut self) {
        if self.fn_param_sid != 0 && self.fn_body_sid == 0 && self.cur_scope() == self.fn_param_sid {
            self.fn_body_sid = self.next_scope_id + 1;
        }
        self.next_scope_id += 1;
        self.scope_ids.push(self.next_scope_id);
        self.scope_start.push(self.id_base.len());
        // save_context (pre_parser.mly): blocks, statements, parameter
        // lists
        self.tyctx_marks.push(self.tyctx_log.len());
    }

    /// Leave the innermost block scope.
    pub fn leave_scope(&mut self) {
        let sid = self.cur_scope();
        while matches!(self.tag_bind.last(), Some((s, _, _)) if *s == sid) {
            self.tag_bind.pop();
        }
        // block-scope typedefs end with their scope
        while matches!(self.typedef_shadow.last(), Some((s, ..)) if *s == sid) {
            let (_, n, t, id, en) = self.typedef_shadow.pop().unwrap();
            match t {
                Some(t) => self.typedefs.insert(n.clone(), t),
                None => self.typedefs.remove(&n),
            };
            match id {
                Some(i) => self.typedef_ids.insert(n.clone(), i),
                None => self.typedef_ids.remove(&n),
            };
            match en {
                Some(e) => self.typedef_enum.insert(n.clone(), e),
                None => self.typedef_enum.remove(&n),
            };
        }
        self.scope_ids.pop();
        self.scope_start.pop();
        if let Some(m) = self.tyctx_marks.pop() {
            self.tyctx_restore(m);
        }
    }

    /// `Env.lookup_composite`: the visible binding of a tag, and whether
    /// it belongs to the current scope (`Env.in_current_scope`).
    fn lookup_tag(&self, tag: &str) -> Option<(usize, bool)> {
        self.tag_bind
            .iter()
            .rev()
            .find(|(_, t, _)| t == tag)
            .map(|(s, _, id)| (*id, self.is_cur_scope(*s)))
    }

    /// `s` is the current scope for tags; the outermost block of a
    /// function body is the parameters' scope (Elab elaborates the body
    /// in their environment).
    fn is_cur_scope(&self, s: u64) -> bool {
        let cur = self.cur_scope();
        s == cur || (self.fn_body_sid != 0 && cur == self.fn_body_sid && s == self.fn_param_sid)
    }

    /// `Env.enter_composite`: a fresh identity for `tag` in the current
    /// scope (one stamp).
    fn enter_tag(&mut self, tag: &str) -> usize {
        self.gensym += 1;
        let id = self.new_id(tag);
        let sid = self.cur_scope();
        self.tag_bind.push((sid, tag.to_string(), id));
        self.events.push(RnEvent::CompositeDecl { id });
        id
    }

    /// Leave the innermost attribution context.
    pub fn pop_ctx(&mut self) {
        self.ctx_stack.pop();
    }

    /// Run `f`, collecting the references it records instead of
    /// attributing them (they are replayed with [Parser::replay_refs]
    /// if the result is kept).
    fn capture_refs<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, PErr>) -> Result<(T, Vec<usize>), PErr> {
        const CAPTURE: usize = usize::MAX;
        let outer = self.refs_of.remove(&CAPTURE);
        self.ctx_stack.push(CAPTURE);
        let r = f(self);
        self.ctx_stack.pop();
        let refs = self.refs_of.remove(&CAPTURE).map(|s| s.into_iter().collect()).unwrap_or_default();
        if let Some(o) = outer {
            self.refs_of.insert(CAPTURE, o);
        }
        r.map(|v| (v, refs))
    }

    fn replay_refs(&mut self, refs: Vec<usize>) {
        for id in refs {
            self.mark_ref(id);
        }
    }

    pub fn err(&self, msg: impl Into<String>) -> PErr {
        let (line, file) = self
            .toks
            .get(self.pos)
            .map(|(_, l, f)| (*l, f.clone()))
            .unwrap_or((1, String::new()));
        let msg = msg.into();
        PErr { msg, line, file }
    }
    pub fn peek(&self) -> &Tok {
        &self.toks[self.pos.min(self.toks.len() - 1)].0
    }
    pub fn peek_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].0
    }
    pub fn next_tok(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }
    pub fn at_punct(&self, p: &str) -> bool {
        matches!(self.peek(), Tok::Punct(x) if *x == p)
    }
    pub fn eat_punct(&mut self, p: &str) -> bool {
        if self.at_punct(p) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    pub fn expect_punct(&mut self, p: &str) -> Result<(), PErr> {
        if self.eat_punct(p) {
            Ok(())
        } else {
            Err(self.err(format!("expected `{}`", p)))
        }
    }
    pub fn at_ident(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Ident(x) if x == s)
    }
    pub fn eat_ident(&mut self, s: &str) -> bool {
        if self.at_ident(s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    pub fn ident_name(&mut self) -> Result<String, PErr> {
        match self.next_tok() {
            Tok::Ident(s) if !is_keyword(&s) => Ok(s),
            t => Err(self.err(format!("expected identifier, got {:?}", t))),
        }
    }
    pub fn is_typedef_name(&self, s: &str) -> bool {
        self.tyctx.contains(s)
    }
    /// Parse and elaborate in an environment that Elab then drops
    /// (array sizes, `_Static_assert`, attribute arguments: `let
    /// expr,env = ...` in a scope of its own): the enumerators and tags
    /// declared inside are not visible afterwards, and the expression
    /// references nothing.
    fn env_dropped<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, PErr>) -> Result<T, PErr> {
        let m = self.enum_log.len();
        let tags = self.tag_bind.len();
        // what it references is folded away (Cleanup sees only the
        // resulting constant or attribute)
        self.no_refs += 1;
        let r = f(self);
        self.no_refs -= 1;
        while self.enum_log.len() > m {
            let (level, name, prev) = self.enum_log.pop().unwrap();
            if let Some(sc) = self.enum_consts.get_mut(level) {
                match prev {
                    Some(b) => {
                        sc.insert(name, b);
                    }
                    None => {
                        sc.remove(&name);
                    }
                }
            }
        }
        self.tag_bind.truncate(tags.min(self.tag_bind.len()));
        r
    }

    /// Elab.elab_definition (Elab.ml 2984-2992): `inline` and
    /// `_Noreturn` declare functions only.
    fn check_fun_specifiers(&self, specs: &Specs, ty: &Type) -> Result<(), PErr> {
        if !matches!(ty, Type::Fun(..)) {
            if specs.inline {
                return Err(self.err("'inline' can only appear on functions"));
            }
            if specs.noreturn {
                return Err(self.err("'_Noreturn' can only appear on functions"));
            }
        }
        Ok(())
    }

    /// The end of an initializer element (Elab.elab_list elaborates each
    /// element in the environment of the initializer and drops what it
    /// declared): the enumerators and tags declared since `mark` are
    /// no longer bound, except for the element's own identifiers
    /// (`ghost_enums`, by token position).
    fn drop_element_env(&mut self, mark: usize, tags: usize) {
        let kill = self.pos as u32;
        let depth = self.enum_consts.len();
        self.ghost_enums.retain(|g| g.0 < depth);
        while self.enum_log.len() > mark {
            let (level, name, prev) = self.enum_log.pop().unwrap();
            if let Some(sc) = self.enum_consts.get_mut(level) {
                let cur = match prev {
                    Some(b) => sc.insert(name.clone(), b),
                    None => sc.remove(&name),
                };
                if let Some((v, id)) = cur {
                    self.ghost_enums.push((level, name, v, id, kill));
                }
            }
        }
        self.tag_bind.truncate(tags.min(self.tag_bind.len()));
    }

    /// In the outermost block of a function body, which shares the
    /// parameters' scope (Elab elaborates the body in the parameters'
    /// environment): `name` is a parameter, or an enumerator of the
    /// parameter list.
    fn param_scope_clash(&self, name: &str) -> bool {
        let ns = self.scopes.len();
        if self.fn_param_sid == 0 || self.proto_depth != 0 || ns < 2 || ns - 2 != self.param_scope {
            return false;
        }
        let off = self.enum_consts.len().saturating_sub(ns);
        // (`__func__` is entered there too, Elab.ml 2895-2898)
        name == "__func__"
            || self.scopes[ns - 2].contains_key(name)
            || self.enum_consts.get(ns - 2 + off).map_or(false, |m| m.contains_key(name))
    }

    /// pre_parser's `declare_varname`.
    pub fn declare_varname(&mut self, s: &str) {
        if self.tyctx.remove(s) {
            self.tyctx_log.push((s.to_string(), true));
        }
    }
    /// pre_parser's `declare_typename`.
    pub fn declare_typename(&mut self, s: &str) {
        if self.tyctx.insert(s.to_string()) {
            self.tyctx_log.push((s.to_string(), false));
        }
    }
    fn tyctx_restore(&mut self, mark: usize) {
        while self.tyctx_log.len() > mark {
            let (n, was) = self.tyctx_log.pop().unwrap();
            if was {
                self.tyctx.insert(n);
            } else {
                self.tyctx.remove(&n);
            }
        }
    }
    /// The context changes since `mark`, as their final states.
    fn tyctx_ops_since(&self, mark: usize) -> Vec<(String, bool)> {
        let mut seen = HashSet::new();
        let mut ops = Vec::new();
        for (n, _) in &self.tyctx_log[mark..] {
            if seen.insert(n.clone()) {
                ops.push((n.clone(), self.tyctx.contains(n)));
            }
        }
        ops
    }

    // ----- sizes (Machine.x86_64) -----
    pub fn sizeof(&self, t: &Type) -> Result<i128, PErr> {
        Ok(match t {
            Type::Void(_) => return Err(self.err("sizeof applied to void")),
            Type::Int(IntSize::IBool, _, _) => 1,
            Type::Int(IntSize::I8, _, _) => 1,
            Type::Int(IntSize::I16, _, _) => 2,
            Type::Int(IntSize::I32, _, _) => 4,
            Type::Long(..) => 8,
            Type::Float(FloatSize::F32, _) => 4,
            Type::Float(FloatSize::F64, _) => 8,
            Type::Ptr(..) | Type::Fun(..) => 8,
            Type::Array(el, n, _) => {
                let sz = self.sizeof(el)?;
                n.to_i128().ok_or_else(|| self.err("array size too large"))? * sz
            }
            Type::Struct(id, _) | Type::Union(id, _) => {
                self.composites
                    .get(id)
                    .filter(|c| c.complete)
                    .map(|c| c.size)
                    .ok_or_else(|| self.err(format!("incomplete type `{}`", id)))?
            }
        })
    }
    pub fn alignof(&self, t: &Type) -> Result<i128, PErr> {
        // Ctypes.align_attr / Cutil.alignof: an alignment attribute
        // overrides the natural alignment
        if let Some(l) = t.attr().alignas {
            if !matches!(t, Type::Void(_) | Type::Fun(..)) {
                return Ok(1i128 << l);
            }
        }
        Ok(match t {
            Type::Void(_) => return Err(self.err("alignof applied to void")),
            Type::Int(IntSize::IBool, _, _) | Type::Int(IntSize::I8, _, _) => 1,
            Type::Int(IntSize::I16, _, _) => 2,
            Type::Int(IntSize::I32, _, _) => 4,
            Type::Long(..) => 8,
            Type::Float(FloatSize::F32, _) => 4,
            Type::Float(FloatSize::F64, _) => 8,
            Type::Ptr(..) | Type::Fun(..) => 8,
            Type::Array(el, _, _) => self.alignof(el)?,
            Type::Struct(id, _) | Type::Union(id, _) => {
                self.composites
                    .get(id)
                    .filter(|c| c.complete)
                    .map(|c| c.align)
                    .ok_or_else(|| self.err(format!("incomplete type `{}`", id)))?
            }
        })
    }

    pub fn compute_layout_bits(&self, def: &Composite) -> Result<CompInfo, PErr> {
        // Ctypes' bit-based layout (layout_field / next_field): positions
        // are bit offsets; a bit-field sits in the `sz`-sized carrier
        // that contains its first bit, or the next one if it overflows.
        fn bitalign_intsize(sz: IntSize) -> i128 {
            match sz {
                IntSize::I8 | IntSize::IBool => 8,
                IntSize::I16 => 16,
                IntSize::I32 => 32,
            }
        }
        let mut offsets = Vec::new();
        if def.is_union {
            let mut size = 0i128;
            let mut align = 1i128;
            for m in &def.members {
                match m {
                    Member::Plain(n, t) => {
                        size = size.max(self.sizeof(t)?);
                        align = align.max(self.alignof(t)?);
                        offsets.push((n.clone(), 0, None));
                    }
                    Member::Bitfield(n, sz, sg, at, w, _) => {
                        let s = bitalign_intsize(*sz);
                        size = size.max(s / 8);
                        if !n.is_empty() {
                            align = align.max(align_attr(at, s / 8));
                        }
                        offsets.push((n.clone(), 0, Some((*sz, *sg, 0, w.to_i128().unwrap_or(0)))));
                    }
                }
            }
            let align = align_attr(&def.attr, align);
            return Ok(CompInfo {
                def: def.clone(),
                size: align_up(size, align),
                align,
                offsets,
                complete: true,
            });
        }
        let mut pos: i128 = 0;
        let mut align = 1i128;
        for m in &def.members {
            match m {
                Member::Plain(n, t) => {
                    let a = self.alignof(t)?;
                    align = align.max(a);
                    let byte = align_up(pos, a * 8) / 8;
                    offsets.push((n.clone(), byte, None));
                    pos = align_up(pos, a * 8) + self.sizeof(t)? * 8;
                }
                Member::Bitfield(n, sz, sg, _at, w, _pad) => {
                    let w = w.to_i128().unwrap_or(0);
                    let s = bitalign_intsize(*sz);
                    // anonymous (padding) bit-fields do not contribute
                    // to the composite's alignment (alignofComposite
                    // skips padding members)
                    if !n.is_empty() {
                        align = align.max(align_attr(_at, s / 8));
                    }
                    if w <= 0 {
                        offsets.push((n.clone(), align_up(pos, s) / 8, Some((*sz, *sg, 0, 0))));
                        pos = align_up(pos, s);
                    } else {
                        let start = (pos / s) * s;
                        let next = start + s;
                        let (byte, bitpos, npos) = if pos + w <= next {
                            (start / 8, pos - start, pos + w)
                        } else {
                            (next / 8, 0, next + w)
                        };
                        offsets.push((n.clone(), byte, Some((*sz, *sg, bitpos, w))));
                        pos = npos;
                    }
                }
            }
        }
        let size_bytes = (pos + 7) / 8;
        let align = align_attr(&def.attr, align);
        Ok(CompInfo {
            def: def.clone(),
            size: align_up(size_bytes, align),
            align,
            offsets,
            complete: true,
        })
    }

    #[allow(dead_code)]
    pub fn compute_layout(&self, def: &Composite) -> Result<CompInfo, PErr> {
        let mut offsets = Vec::new();
        if def.is_union {
            let mut size = 0i128;
            let mut align = 1i128;
            for m in &def.members {
                match m {
                    Member::Plain(n, t) => {
                        size = size.max(self.sizeof(t)?);
                        align = align.max(self.alignof(t)?);
                        offsets.push((n.clone(), 0, None));
                    }
                    Member::Bitfield(n, sz, sg, _at, w, _) => {
                        let unit = intsize_bytes(*sz);
                        size = size.max(unit);
                        align = align.max(unit);
                        let bitpos = 0i128;
                        offsets.push((
                            n.clone(),
                            0,
                            Some((*sz, *sg, bitpos, w.to_i128().unwrap_or(0))),
                        ));
                    }
                }
            }
            Ok(CompInfo {
                def: def.clone(),
                size: align_up(size, align),
                align,
                offsets,
                complete: true,
            })
        } else {
            let mut cur = 0i128;
            let mut align = 1i128;
            // bitfield state: current unit
            let mut bf_unit_start: Option<i128> = None;
            let mut bf_bits_used: i128 = 0;
            let mut bf_unit_size: i128 = 0;
            for m in &def.members {
                match m {
                    Member::Plain(n, t) => {
                        // close any open bitfield unit
                        if let Some(start) = bf_unit_start.take() {
                            cur = start + bf_unit_size;
                            bf_bits_used = 0;
                            bf_unit_size = 0;
                        }
                        if n.is_empty() {
                            continue;
                        }
                        let a = self.alignof(t)?;
                        align = align.max(a);
                        cur = align_up(cur, a);
                        offsets.push((n.clone(), cur, None));
                        cur += self.sizeof(t)?;
                    }
                    Member::Bitfield(n, sz, sg, _at, w, _pad) => {
                        let w = w.to_i128().unwrap_or(0);
                        let unit = intsize_bytes(*sz);
                        align = align.max(unit);
                        if w == 0 {
                            if let Some(start) = bf_unit_start.take() {
                                cur = start + bf_unit_size;
                            }
                            bf_bits_used = 0;
                            bf_unit_size = 0;
                            cur = align_up(cur, unit);
                            continue;
                        }
                        let need_new = match bf_unit_start {
                            None => true,
                            Some(_) => {
                                bf_bits_used + w > bf_unit_size * 8
                                    || intsize_bytes(*sz) != bf_unit_size
                            }
                        };
                        if need_new {
                            if let Some(start) = bf_unit_start.take() {
                                cur = start + bf_unit_size;
                            }
                            cur = align_up(cur, unit);
                            bf_unit_start = Some(cur);
                            bf_unit_size = unit;
                            bf_bits_used = 0;
                        }
                        let start = bf_unit_start.unwrap();
                        // LSB-first packing (bitfields_msb_first = false):
                        // Ctypes numbers bit positions from the MSB in its
                        // Bits representation; we store the LSB offset and
                        // convert at print/use sites if needed.
                        let bitpos = bf_bits_used;
                        offsets.push((n.clone(), start, Some((*sz, *sg, bitpos, w))));
                        bf_bits_used += w;
                    }
                }
            }
            if let Some(start) = bf_unit_start.take() {
                cur = start + bf_unit_size;
            }
            Ok(CompInfo {
                def: def.clone(),
                size: align_up(cur, align),
                align,
                offsets,
                complete: true,
            })
        }
    }

    /// Register a string literal's content and return a placeholder
    /// name.  The real `__stringlit_N` names are assigned in
    /// `convert_program` (after pruning), in the order C2C's
    /// conversion encounters them, as in `name_for_string_literal`.
    /// Elaborates an expression whose result Elab drops (attribute
    /// arguments, `__builtin_constant_p`): its errors count, but it
    /// references nothing for Cleanup and C2C never names its string
    /// literals.
    pub fn elab_discard(&mut self, r: &Raw) -> Result<(), PErr> {
        let (ns, nw) = (self.strings.len(), self.wstrings.len());
        self.no_refs += 1;
        let res = self.elab_rvalue(r);
        self.no_refs -= 1;
        for sl in self.strings.drain(ns..) {
            self.string_map.remove(&sl.bytes);
        }
        for (_, codes, k) in self.wstrings.drain(nw..) {
            self.wstring_map.remove(&(codes, k));
        }
        res.map(|_| ())
    }

    pub fn string_literal(&mut self, bytes: &[u8]) -> String {
        if let Some(n) = self.string_map.get(bytes) {
            return n.clone();
        }
        let name = format!("\u{1}S{}", self.strings.len());
        self.strings.push(StringLit { name: name.clone(), bytes: bytes.to_vec() });
        self.string_map.insert(bytes.to_vec(), name.clone());
        name
    }

    /// C2C.name_for_wide_string_literal: keyed by the characters and
    /// the integer kind.
    pub fn wide_string_literal(&mut self, codes: &[u32], kind: CharKind) -> String {
        let key = (codes.to_vec(), kind);
        if let Some(n) = self.wstring_map.get(&key) {
            return n.clone();
        }
        let name = format!("\u{1}W{}", self.wstrings.len());
        self.wstrings.push((name.clone(), codes.to_vec(), kind));
        self.wstring_map.insert(key, name.clone());
        name
    }

    /// C2C.typeWideStringLiteral.
    pub fn wide_string_ty(len: usize, kind: CharKind) -> Type {
        Type::Array(Box::new(char_kind_type(kind)), BigInt::from_i128(len as i128 + 1), Attr::none())
    }

    /// The innermost binding of an ordinary identifier among the
    /// variables and the enumeration constants (Env.lookup_ident):
    /// `Ok(Some(scope))` a variable of `scopes[scope]`, `Ok(None)` a
    /// file-scope identifier (or none), `Err((value, id))` an
    /// enumeration constant.  `enum_consts[i + 1]` is the scope of
    /// `scopes[i]`, `enum_consts[0]` the file scope.
    fn ordinary_binding(&self, name: &str) -> Result<Option<usize>, (&BigInt, usize)> {
        let off = self.enum_consts.len().saturating_sub(self.scopes.len());
        // (an enumerator declared after the identifier's token is not
        // yet in Elab's environment)
        let visible = |id: &usize| self.enum_decl_pos.get(id).map_or(true, |p| *p < self.lookup_pos.get());
        let lp = self.lookup_pos.get();
        let ghost = |level: usize| {
            self.ghost_enums
                .iter()
                .rev()
                .find(|(l, n, _, id, kill)| *l == level && n == name && visible(id) && lp < *kill)
                .map(|(_, _, v, id, _)| (v, *id))
        };
        for i in (0..self.scopes.len()).rev() {
            // (both in one scope only for a block `extern` then an
            // enumerator, which Elab allows: the enumerator is the later)
            if let Some((v, id)) = self.enum_consts.get(i + off).and_then(|m| m.get(name)) {
                if visible(id) {
                    return Err((v, *id));
                }
            }
            if let Some(b) = ghost(i + off) {
                return Err(b);
            }
            if self.scopes[i].contains_key(name) {
                return Ok(Some(i));
            }
        }
        for lvl in (0..off.min(self.enum_consts.len())).rev() {
            if let Some((v, id)) = self.enum_consts[lvl].get(name) {
                if visible(id) {
                    return Err((v, *id));
                }
            }
            if let Some(b) = ghost(lvl) {
                return Err(b);
            }
        }
        Ok(None)
    }

    pub fn lookup_var(&self, name: &str) -> Option<Type> {
        match self.ordinary_binding(name) {
            Ok(Some(i)) => self.scopes[i].get(name).map(|(_, t)| t.clone()),
            Ok(None) => self.global_types.get(name).map(|(t, _)| t.clone()),
            Err(_) => None,
        }
    }
    pub fn lookup_actual_name(&mut self, name: &str) -> String {
        let refs = self.sizeof_depth == 0;
        for sc in self.scopes.iter().rev() {
            if let Some((actual, _)) = sc.get(name) {
                let actual = actual.clone();
                if let Some(id) = id_of(&actual) {
                    if refs {
                        self.mark_ref(id);
                    }
                }
                return actual;
            }
        }
        match self.find_global_id(name) {
            Some(id) => {
                if refs {
                    self.mark_ref(id);
                }
                id_str(id)
            }
            None => name.to_string(),
        }
    }
    pub fn enum_val(&self, name: &str) -> Option<BigInt> {
        match self.ordinary_binding(name) {
            Err((v, _)) => Some(v.clone()),
            _ => None,
        }
    }
    /// Cleanup: an enumerator used in an evaluated expression keeps its
    /// enumeration (and so reserves its name in Rename).
    pub fn mark_enum_ref(&mut self, name: &str) {
        if self.sizeof_depth == 0 {
            if let Some(cid) = self.enum_id_of(name) {
                self.mark_ref(cid);
            }
        }
    }
    /// The identifier of an enumerator constant, if in scope.
    pub fn enum_id_of(&self, name: &str) -> Option<usize> {
        match self.ordinary_binding(name) {
            Err((_, id)) => Some(id),
            _ => None,
        }
    }
}

impl Parser {
    /// `Env.find_member`: the path to member `m` of composite `tag`,
    /// through anonymous struct/union members (`<anon>_N`), outermost
    /// first.
    pub fn member_chain(&self, tag: &str, m: &str) -> Option<Vec<String>> {
        let info = self.composites.get(tag)?;
        // (a member of this composite first: the `<anon>_N` names of an
        // explicit path are local to each composite)
        if info.def.members.iter().any(|mem| matches!(mem, Member::Plain(n, _) | Member::Bitfield(n, ..) if n == m)) {
            return Some(vec![m.to_string()]);
        }
        for mem in &info.def.members {
            match mem {
                Member::Plain(n, Type::Struct(t, _) | Type::Union(t, _)) if n.starts_with("<anon>_") => {
                    if let Some(mut rest) = self.member_chain(t, m) {
                        rest.insert(0, n.clone());
                        return Some(rest);
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// `e.m` (`e->m` if `arrow`) where `m` is reached through anonymous
    /// members of the composite type `sty`: the explicit access path
    /// (Elab, MEMBEROF / MEMBEROFPTR), or `None` for a direct member.
    pub fn anon_member_access(&self, sty: &Type, e: &Raw, m: &str, arrow: bool) -> Option<Raw> {
        let tag = match sty {
            Type::Struct(t, _) | Type::Union(t, _) => t,
            _ => return None,
        };
        let chain = self.member_chain(tag, m)?;
        if chain.len() < 2 {
            return None;
        }
        let mut r = Raw::Member(Box::new(e.clone()), chain[0].clone(), arrow);
        for n in &chain[1..] {
            r = Raw::Member(Box::new(r), n.clone(), false);
        }
        Some(r)
    }
}

pub fn intsize_bytes(sz: IntSize) -> i128 {
    match sz {
        IntSize::IBool | IntSize::I8 => 1,
        IntSize::I16 => 2,
        IntSize::I32 => 4,
    }
}

// ---------- specifiers and declarators --------------------------------

/// The type-qualifier keywords (and their GNU spellings).
const QUALIFIERS: &[&str] = &[
    "const", "__const__", "__const", "volatile", "__volatile__", "__volatile", "restrict",
    "__restrict", "__restrict__",
];

/// `Ctyping.type_of_member`: the type of `Efield r f` is the member's
/// type with the `volatile` attribute of the composite type of `r` added
/// at top level (`change_attributes (attr_add_volatile ...)`: on an array
/// member it is the array's own attribute, unlike Elab's typing).
pub fn member_access_type(composite: &Type, member: &Type) -> Type {
    if composite.attr().volatile {
        match member {
            Type::Void(_) | Type::Fun(..) => member.clone(),
            t => {
                let mut a = t.attr();
                a.volatile = true;
                t.with_attr(a)
            }
        }
    } else {
        member.clone()
    }
}

/// Do two declared types of one identifier differ in their standard
/// qualifiers, as `Cutil.combine_types AttrCompat` sees them?  Shapes
/// that do not correspond are not judged here (`false`).  `ignore_top`:
/// the top-level qualifiers do not count (`AttrIgnoreTop`, used for the
/// parameters of function types, and kept through array elements).
pub fn quals_mismatch(t1: &Type, t2: &Type, ignore_top: bool) -> bool {
    let differ = |a1: &Attr, a2: &Attr| {
        !ignore_top && (a1.volatile != a2.volatile || a1.konst != a2.konst)
    };
    match (t1, t2) {
        (Type::Ptr(e1, a1), Type::Ptr(e2, a2)) => differ(a1, a2) || quals_mismatch(e1, e2, false),
        (Type::Array(e1, _, a1), Type::Array(e2, _, a2)) => {
            differ(a1, a2) || quals_mismatch(e1, e2, ignore_top)
        }
        (Type::Fun(p1, r1, c1), Type::Fun(p2, r2, c2)) => {
            quals_mismatch(r1, r2, false)
                || (!c1.unproto
                    && !c2.unproto
                    && p1.len() == p2.len()
                    && p1.iter().zip(p2.iter()).any(|(x, y)| quals_mismatch(x, y, true)))
        }
        (Type::Int(s1, g1, a1), Type::Int(s2, g2, a2)) if s1 == s2 && g1 == g2 => differ(a1, a2),
        (Type::Long(g1, a1), Type::Long(g2, a2)) if g1 == g2 => differ(a1, a2),
        (Type::Float(s1, a1), Type::Float(s2, a2)) if s1 == s2 => differ(a1, a2),
        (Type::Struct(i1, a1), Type::Struct(i2, a2)) | (Type::Union(i1, a1), Type::Union(i2, a2))
            if i1 == i2 =>
        {
            differ(a1, a2)
        }
        (Type::Void(v1), Type::Void(v2)) => !ignore_top && (v1.konst != v2.konst || v1.volatile != v2.volatile),
        _ => false,
    }
}

/// The parameter part of `Cutil.combine_types` on two prototypes of one
/// function: the top-level qualifiers of corresponding parameters are
/// united (`AttrIgnoreTop` → `add_attributes`).  `t` gives the shape.
pub fn union_param_quals(t: &Type, other: &Type) -> Type {
    match (t, other) {
        (Type::Fun(p1, r, c1), Type::Fun(p2, _, c2))
            if !c1.unproto && !c2.unproto && p1.len() == p2.len() =>
        {
            let ps = p1
                .iter()
                .zip(p2.iter())
                .map(|(x, y)| x.add_quals(Quals::of_attr(&y.attr())))
                .collect();
            Type::Fun(ps, r.clone(), c1.clone())
        }
        _ => t.clone(),
    }
}

/// The prototype part of `Cutil.combine_types` (Cutil.ml 337-411) on two
/// declarations of one function: an unprototyped type (`int h();`) takes
/// the parameters and the variadic flag of a prototyped one, whichever
/// comes first; this fails (`comp_conv`) when a parameter type is
/// changed by the default argument promotions (`char`, `short`,
/// `_Bool`, `float`).  Two prototypes must agree on the number of
/// parameters and the variadic flag.  `new` gives the shape otherwise.
pub fn combine_unproto(old: &Type, new: &Type) -> Option<Type> {
    let conv_ok = |ps: &[Type]| {
        ps.iter().all(|t| {
            !matches!(
                t,
                Type::Int(IntSize::I8 | IntSize::I16 | IntSize::IBool, _, _)
                    | Type::Float(FloatSize::F32, _)
            )
        })
    };
    match (old, new) {
        (Type::Fun(po, _, co), Type::Fun(_, r, cn)) if cn.unproto && !co.unproto => {
            if !conv_ok(po) {
                return None;
            }
            let cc = CallConv { vararg: co.vararg.clone(), unproto: false, structret: cn.structret };
            Some(Type::Fun(po.clone(), r.clone(), cc))
        }
        (Type::Fun(_, _, co), Type::Fun(pn, _, cn)) if co.unproto && !cn.unproto => {
            if !conv_ok(pn) {
                return None;
            }
            Some(new.clone())
        }
        // two prototypes: same number of parameters, same variadic flag
        (Type::Fun(po, _, co), Type::Fun(pn, _, cn))
            if po.len() != pn.len() || co.vararg.is_some() != cn.vararg.is_some() =>
        {
            None
        }
        _ => Some(new.clone()),
    }
}

/// The composite type of two compatible types (`Cutil.combine_types`,
/// the shape part): an array of unknown size takes the other's size,
/// at any depth (pointers, arrays, parameters and results of
/// prototypes); attributes are the new type's.
pub fn combine_deep(old: &Type, new: &Type) -> Type {
    // (`comp_attr AttrCompat`: the non-standard attributes are united,
    // so the largest alignment of either declaration stays)
    let al = |a1: &Attr, a2: &Attr| Attr {
        alignas: match (a1.alignas, a2.alignas) {
            (Some(x), Some(y)) => Some(x.max(y)),
            (x, None) => x,
            (None, y) => y,
        },
        galign: a1.galign.max(a2.galign),
        ..a2.clone()
    };
    match (old, new) {
        (Type::Ptr(a, a1), Type::Ptr(b, at)) => Type::Ptr(Box::new(combine_deep(a, b)), al(a1, at)),
        (Type::Array(e1, n1, a1), Type::Array(e2, n2, a2)) => {
            let el = Box::new(combine_deep(e1, e2));
            if a2.ekind && !a1.ekind {
                Type::Array(el, n1.clone(), Attr { ekind: false, ..al(a1, a2) })
            } else {
                Type::Array(el, n2.clone(), al(a1, a2))
            }
        }
        (Type::Int(_, _, a1), Type::Int(s, g, a2)) => Type::Int(*s, *g, al(a1, a2)),
        (Type::Long(_, a1), Type::Long(g, a2)) => Type::Long(*g, al(a1, a2)),
        (Type::Float(_, a1), Type::Float(s, a2)) => Type::Float(*s, al(a1, a2)),
        (Type::Struct(_, a1), Type::Struct(i, a2)) => Type::Struct(i.clone(), al(a1, a2)),
        (Type::Union(_, a1), Type::Union(i, a2)) => Type::Union(i.clone(), al(a1, a2)),
        // (an unprototyped function takes the other's parameters)
        (Type::Fun(p1, r1, c1), Type::Fun(_, r2, c2)) if !c1.unproto && c2.unproto => {
            let cc = CallConv { vararg: c1.vararg.clone(), unproto: false, structret: c2.structret };
            Type::Fun(p1.clone(), Box::new(combine_deep(r1, r2)), cc)
        }
        (Type::Fun(p1, r1, c1), Type::Fun(p2, r2, c2)) => {
            let ps = if !c1.unproto && !c2.unproto && p1.len() == p2.len() {
                p1.iter().zip(p2.iter()).map(|(a, b)| combine_deep(a, b)).collect()
            } else {
                p2.clone()
            };
            Type::Fun(ps, Box::new(combine_deep(r1, r2)), c2.clone())
        }
        _ => new.clone(),
    }
}

/// `Cutil.is_qualified_array`: an array type carrying a type qualifier
/// itself, at any depth of array, pointer or function-result derivation.
pub fn is_qualified_array(t: &Type) -> bool {
    match t {
        Type::Array(el, _, a) => a.volatile || a.konst || is_qualified_array(el),
        Type::Ptr(el, _) => is_qualified_array(el),
        Type::Fun(_, r, _) => is_qualified_array(r),
        _ => false,
    }
}

/// The GCC attributes and `_Alignas` specifiers that change the
/// Csyntax program (Elab.elab_attributes, enter_gcc_attr; C2C.convertAttr,
/// PackedStructs): the alignment requested by `aligned(n)` / `_Alignas`
/// (in bytes, the largest one, Cutil.alignas_attribute) and the
/// parameters of `packed` (Cutil.packing_parameters).  Other attributes
/// are dropped by C2C and ignored here.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct GAttrs {
    pub align: Option<i128>,
    /// An `_Alignas` is among them (Cutil.has_std_alignas).
    pub std_alignas: bool,
    /// The largest `_Alignas` (`AAlignas`, of class `Attr_object`: it
    /// never goes to a struct/union/enum being defined).
    pub std_align: Option<i128>,
    /// The largest of the `aligned` ones (`Attr::galign`).
    pub galign: Option<i128>,
    /// The distinct `packed` attributes (by their arguments: Elab's
    /// attribute sets merge equal ones only).
    pub packed_args: Vec<Vec<i128>>,
    pub packed: Option<(i128, i128, bool)>,
    /// A `structreturn`/`__structreturn` attribute (C2C.convertCallconv,
    /// C2C.ml 435-436: `cc_structret`).
    pub structreturn: bool,
    /// An attribute of class `Attr_object` (C2C.attributes: `section`,
    /// `unused`), not allowed in a typedef (Elab.enter_typedef).
    pub object_attr: bool,
    /// The distinct `section` attributes: the string, or `None` for any
    /// other argument list (Sections.get_attr_section).
    pub sections: Vec<Option<Vec<u8>>>,
}

impl GAttrs {
    pub fn merge(&mut self, o: GAttrs) {
        self.align = max_align(self.align, o.align);
        self.galign = max_align(self.galign, o.galign);
        for a in o.packed_args {
            if !self.packed_args.contains(&a) {
                self.packed_args.push(a);
            }
        }
        self.std_alignas |= o.std_alignas;
        self.std_align = max_align(self.std_align, o.std_align);
        self.structreturn |= o.structreturn;
        self.object_attr |= o.object_attr;
        for x in o.sections {
            if !self.sections.contains(&x) {
                self.sections.push(x);
            }
        }
        if o.packed.is_some() {
            self.packed = o.packed;
        }
    }
}

pub fn max_align(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (x, None) => x,
        (None, y) => y,
    }
}

/// `Cutil.add_attributes_type` of an alignment attribute: on the type
/// itself (an array type included: it is not a standard qualifier);
/// `void` and function types have no Csyntax attributes.  The result is
/// the largest alignment (Cutil.alignas_attribute, C2C.convertAttr: the
/// base-2 logarithm).  An alignment of 0 is no alignment.
/// `add_align` of the attributes `g` (their largest alignment, and that
/// of their `aligned` ones: `Attr::galign`).
pub fn add_gattrs_align(t: &Type, g: &GAttrs) -> Type {
    let t = add_align(t, g.align);
    match g.galign {
        Some(n) if n > 0 && !matches!(t, Type::Void(_) | Type::Fun(..)) => {
            let mut a = t.attr();
            let cur = a.galign.map(|l| 1i128 << l);
            a.galign = Some(log2(max_align(cur, Some(n)).unwrap()) as u8);
            t.with_attr(a)
        }
        _ => t,
    }
}

pub fn add_align(t: &Type, n: Option<i128>) -> Type {
    let n = match n {
        Some(n) if n > 0 => n,
        _ => return t.clone(),
    };
    if matches!(t, Type::Void(_) | Type::Fun(..)) {
        return t.clone();
    }
    let mut a = t.attr();
    let cur = a.alignas.map(|l| 1i128 << l);
    let m = max_align(cur, Some(n)).unwrap();
    a.alignas = Some(log2(m) as u8);
    t.with_attr(a)
}

/// `Cutil.change_attributes_type env (set_alignas_attr al)`
/// (PackedStructs): the alignment of the type, and of the element
/// types of an array type.  An alignment requested by `aligned` stays
/// (only the `_Alignas` attributes are replaced): the largest of `al`
/// and the `aligned` ones counts (`Cutil.alignas_attribute`).
pub fn set_alignas(t: &Type, al: i128) -> Type {
    let set = |t: &Type| -> Type {
        if matches!(t, Type::Void(_) | Type::Fun(..)) {
            return t.clone();
        }
        let mut a = t.attr();
        let g = a.galign.map(|l| 1i128 << l);
        a.alignas = Some(log2(max_align(g, Some(al)).unwrap()) as u8);
        t.with_attr(a)
    };
    match t {
        Type::Array(el, n, a) => set(&Type::Array(Box::new(set_alignas(el, al)), n.clone(), a.clone())),
        _ => set(t),
    }
}

fn log2(n: i128) -> i128 {
    let mut k = 0;
    while (1i128 << (k + 1)) <= n {
        k += 1;
    }
    k
}

#[derive(Clone, Debug, Default)]
pub struct Specs {
    /// The attributes of the specifier list that apply to the declared
    /// names (Elab: the leftover `!attr` of `elab_specifier`).
    pub attrs: GAttrs,
    /// `register` (Storage_register; `storage` says `Auto`).
    pub register: bool,
    /// A type specifier was written (`specs.ty` defaults to `int`).
    pub has_type_spec: bool,
    pub storage: Option<Storage>,
    pub inline: bool,
    pub ty: Option<Type>,
    pub is_typedef_name: bool,
    pub has_const: bool,
    pub has_volatile: bool,
    pub typedef_name: Option<String>,
    /// The enumeration (tag identifier) the specified type is, directly
    /// or through a typedef (Elab's `TEnum`, an `int` here).
    pub enum_tag: Option<usize>,
    /// `restrict` among the specifiers (Elab.elab_specifier's
    /// restrict_check).
    pub has_restrict: bool,
    /// `_Noreturn`.
    pub noreturn: bool,
}

impl Specs {
    /// A storage class or a function specifier, which a
    /// specifier_qualifier_list (members, type names) cannot have.
    pub fn has_storage_or_funspec(&self) -> bool {
        self.storage.is_some() || self.register || self.inline || self.noreturn
    }
}

/// The declarator derives a function type itself (parentheses and
/// attributes aside), rather than through a typedef name.
/// The derivation nearest the name decides (`*f(void)` is a function,
/// `(*f)(void)` a pointer).
pub fn decl_is_fun_syntax(d: &Decl) -> bool {
    // the derivation applied directly to the name, if any
    fn nearest(d: &Decl) -> Option<&Decl> {
        match d {
            Decl::Ident(_) => None,
            Decl::Paren(x) | Decl::Attrs(x, _) => nearest(x),
            Decl::Ptr(x, _) | Decl::Array(x, _, _) | Decl::Fun(x, _, _, _) => {
                Some(nearest(x).unwrap_or(d))
            }
        }
    }
    matches!(nearest(d), Some(Decl::Fun(..)))
}

#[derive(Clone, Debug)]
pub enum Decl {
    Ident(Option<String>),
    Ptr(Box<Decl>, Quals),
    Array(Box<Decl>, Option<BigInt>, Quals),
    /// params, unprototyped (`()`: Elab's `TFun(_, None, ..)`), variadic
    Fun(Box<Decl>, Vec<(Option<String>, Type)>, bool, bool),
    Paren(Box<Decl>),
    /// Attributes inside a declarator (after `*`, in `[ ]`, after the
    /// declarator): `Elab.get_nontype_attrs` moves the non-type ones to
    /// the outermost derived type, i.e. the declared name's type.
    Attrs(Box<Decl>, GAttrs),
}

/// The attributes of the declarator `d` (outside its parameters).
pub fn decl_attrs(d: &Decl) -> GAttrs {
    match d {
        Decl::Ident(_) => GAttrs::default(),
        Decl::Ptr(i, _) | Decl::Array(i, _, _) | Decl::Fun(i, _, _, _) | Decl::Paren(i) => decl_attrs(i),
        Decl::Attrs(i, a) => {
            let mut r = decl_attrs(i);
            r.merge(a.clone());
            r
        }
    }
}

/// The type of the name declared by `specs` and `d` (Elab.elab_specifier
/// and elab_type_declarator, then the name's attributes): the
/// alignment attributes of the specifier list and of the declarator go
/// to the declared name's type; those of a typedef stay where the
/// typedef puts them.
pub fn decl_type(specs: &Specs, d: &Decl) -> Type {
    let base = specs.ty.clone().unwrap_or(t_int32());
    let mut t = apply_decl(d, base);
    // Elab.elab_type_declarator (Elab.ml 897-950): an attribute of
    // unknown class on the base type moves outward through pointer and
    // array declarators (get_nontype_attrs) to the first function type;
    // one after the declarator applies to the declared type
    // (elab_name).  C2C reads `structreturn` there.
    fn mark_inner(t: &mut Type) -> bool {
        match t {
            Type::Ptr(el, _) | Type::Array(el, _, _) => mark_inner(el),
            Type::Fun(_, r, cc) => {
                if !mark_inner(r) {
                    cc.structret = true;
                }
                true
            }
            _ => false,
        }
    }
    if specs.attrs.structreturn {
        mark_inner(&mut t);
    }
    if let Decl::Attrs(_, a) = d {
        if a.structreturn {
            if let Type::Fun(_, _, cc) = &mut t {
                cc.structret = true;
            }
        }
    }
    let mut g = specs.attrs.clone();
    g.merge(decl_attrs(d));
    add_gattrs_align(&t, &g)
}

pub fn apply_decl(d: &Decl, base: Type) -> Type {
    match d {
        Decl::Ident(_) => base,
        // Elab.elab_type_declarator: the qualifiers of `* q` qualify
        // the pointer, those of `[q n]` the array type itself (only
        // legal for the outermost array of a parameter, which becomes a
        // pointer with these qualifiers: Cutil.argument_conversion).
        Decl::Ptr(inner, q) => apply_decl(inner, Type::Ptr(Box::new(base), q.to_attr())),
        Decl::Paren(inner) | Decl::Attrs(inner, _) => apply_decl(inner, base),
        Decl::Array(inner, n, q) => {
            let sz = n.clone().unwrap_or_else(|| BigInt::zero());
            let t = Type::Array(Box::new(base), sz, q.to_attr());
            // `[]`: Elab's incomplete `TArray(_, None, _)` (`Attr::ekind`)
            let t = if n.is_none() { t.with_kind() } else { t };
            apply_decl(inner, t)
        }
        Decl::Fun(inner, params, unproto, variadic) => {
            let args: Vec<Type> = params.iter().map(|(_, t)| decl_fun_arg_type(t.clone())).collect();
            let cc = CallConv {
                vararg: if *variadic {
                    Some(BigInt::from_i128(params.len() as i128))
                } else {
                    None
                },
                // C2C.convertCallconv: `cc_unproto = (targs = None)`
                unproto: *unproto,
                structret: false,
            };
            apply_decl(inner, Type::Fun(args, Box::new(base), cc))
        }
    }
}

fn decl_fun_arg_type(t: Type) -> Type {
    // array and function parameters decay in the printed type?  Elab keeps
    // the declared parameter type after conversion: arrays decay to ptr
    // (Cutil: parameter types are converted with typeconv in C2C).
    match t {
        Type::Array(el, _, at) => Type::Ptr(el, Attr { ekind: false, ..at }),
        Type::Fun(..) => t_ptr(t),
        _ => t,
    }
}

/// Merge redeclarations of one variable (tentative-definition
/// completion): an incomplete array extent is filled by a complete
/// redeclaration, and a complete one is not shrunk back.
pub fn merge_tentative_type(old: &Type, new: &Type) -> Type {
    // (the alignment attributes of both are kept: `comp_attr AttrCompat`)
    let al = |a1: &Attr, a2: &Attr| Attr {
        alignas: a1.alignas.max(a2.alignas),
        galign: a1.galign.max(a2.galign),
        ..a2.clone()
    };
    match (old, new) {
        (Type::Array(el1, n1, at1), Type::Array(el2, n2, at2))
            if el1 == el2 && *n1 == BigInt::zero() && *n2 != BigInt::zero() =>
        {
            Type::Array(el2.clone(), n2.clone(), al(at2, at1)).sized()
        }
        (Type::Array(el1, n1, at1), Type::Array(el2, n2, at2))
            if el1 == el2 && *n1 != BigInt::zero() && *n2 == BigInt::zero() =>
        {
            Type::Array(el1.clone(), n1.clone(), al(at1, at2)).sized()
        }
        _ => new.clone(),
    }
}

/// A declarator that is its identifier, possibly parenthesized
/// (pre_parser.mly's `Decl_ident`).
fn decl_is_ident(d: &Decl) -> bool {
    match d {
        Decl::Ident(Some(_)) => true,
        Decl::Paren(i) | Decl::Attrs(i, _) => decl_is_ident(i),
        _ => false,
    }
}

/// The same, by reference.
pub fn strip_parens_ref(r: &Raw) -> &Raw {
    match r {
        Raw::Unary(op, inner) if op == "paren" => strip_parens_ref(inner),
        r => r,
    }
}

/// An expression without its parentheses (Cabs has none).
pub fn strip_parens(r: Raw) -> Raw {
    match r {
        Raw::Unary(op, inner) if op == "paren" => strip_parens(*inner),
        r => r,
    }
}

pub fn decl_name(d: &Decl) -> Option<String> {
    match d {
        Decl::Ident(n) => n.clone(),
        Decl::Ptr(i, _) | Decl::Array(i, _, _) | Decl::Fun(i, _, _, _) | Decl::Paren(i) | Decl::Attrs(i, _) => {
            decl_name(i)
        }
    }
}

impl Parser {
    /// Skip GCC attributes.  The attributes that change the Csyntax
    /// program are not implemented and are rejected rather than dropped:
    /// `aligned(n)` (Elab's alignment attribute, printed as
    /// `attr_alignas` and used by the layout) and `packed` (Elab's
    /// `PackedStructs` under `-fpacked-structs`, part of `-fall`).
    /// `aligned` without an argument is ignored by Elab too.
    fn skip_attributes(&mut self) -> Result<(), PErr> {
        self.parse_attrs().map(|_| ())
    }

    /// `Elab.elab_attr_arg` of an argument of `aligned` / `packed` /
    /// `_Alignas`: `Some(n)` for an integer constant, `Err` for an
    /// argument that is not one (a variable, a string: "requested
    /// alignment is not an integer constant"), `None` for a non-constant
    /// expression (`Wrong_attr_arg`: the attribute is ignored).
    fn attr_int_arg(&mut self, r: &Raw) -> Result<Option<i128>, PErr> {
        if let Raw::Ident(n, ident_pos) = r { self.lookup_pos.set(*ident_pos);
            if self.lookup_var(n).is_some() || self.enum_val(n).is_none() {
                return Err(self.err("requested alignment is not an integer constant"));
            }
        }
        if matches!(r, Raw::Str(_) | Raw::WideStr(..)) {
            return Err(self.err("requested alignment is not an integer constant"));
        }
        // Elab.elab_attr_arg: the argument is elaborated (its errors
        // count), then Ceval.constant_expr at the argument's type
        self.elab_discard(r)?;
        match self.integer_expr(r, "") {
            Ok(v) => Ok(Some(v.to_i128().unwrap_or(i128::MAX))),
            Err(_) => Ok(None),
        }
    }

    /// `Elab.check_alignment`.
    fn check_alignment(&self, n: i128) -> Result<(), PErr> {
        if !(n == 0 || (n > 0 && n & (n - 1) == 0)) {
            return Err(self.err(format!("requested alignment {} is not a power of 2", n)));
        }
        // Elab.check_alignment: it must fit OCaml's 63-bit `int`
        if n > (1i128 << 62) - 1 {
            return Err(self.err(format!("requested alignment {} is too large", n)));
        }
        Ok(())
    }

    /// `aligned` / `packed` with their arguments (Elab.enter_gcc_attr).
    fn enter_gcc_attr(&mut self, name: &str, args: Option<Vec<Raw>>, out: &mut GAttrs) -> Result<(), PErr> {
        let args = match args {
            None => vec![],
            Some(a) => a,
        };
        let mut ints = Vec::new();
        for a in &args {
            match self.attr_int_arg(a) {
                Ok(Some(n)) => ints.push(n),
                // a non-constant argument: the attribute is ignored
                Ok(None) => return Ok(()),
                Err(e) if name.contains("aligned") => return Err(e),
                Err(_) => return Err(self.err("ill-formed 'packed' attribute")),
            }
        }
        match name {
            "aligned" | "__aligned__" => match ints.as_slice() {
                [] => {}
                [n] => {
                    self.check_alignment(*n)?;
                    out.align = max_align(out.align, Some(*n));
                    out.galign = max_align(out.galign, Some(*n));
                }
                _ => return Err(self.err("'aligned' attribute takes no more than 1 argument")),
            },
            _ => {
                let p = match ints.as_slice() {
                    [] => (1, 0, false),
                    [n] => (*n, 0, false),
                    [n, p] => (*n, *p, false),
                    [n, p, q] if *q == 0 || *q == 1 => (*n, *p, *q == 1),
                    _ => return Err(self.err("ill-formed 'packed' attribute")),
                };
                self.check_alignment(p.0)?;
                self.check_alignment(p.1)?;
                out.packed = Some(p);
                if !out.packed_args.contains(&ints) {
                    out.packed_args.push(ints);
                }
            }
        }
        Ok(())
    }

    /// An `attribute_specifier_list` (Parser.vy 574-612): GCC
    /// `__attribute__((...))` lists, `__packed__(...)` and `_Alignas(...)`;
    /// `__declspec(...)` and `asm(...)` are skipped.  Returns the
    /// attributes that matter (`GAttrs`).
    fn parse_attrs(&mut self) -> Result<GAttrs, PErr> {
        // (Elab.elab_attr_arg drops the environment of its expression)
        self.env_dropped(|p| p.parse_attrs_inner())
    }

    fn parse_attrs_inner(&mut self) -> Result<GAttrs, PErr> {
        let mut out = GAttrs::default();
        loop {
            if self.at_ident("__attribute__") || self.at_ident("__attribute") {
                self.pos += 1;
                self.expect_punct("(")?;
                self.expect_punct("(")?;
                // gcc_attribute_list: possibly empty items, separated by `,`
                loop {
                    if let Tok::Ident(w) = self.peek().clone() {
                        // gcc_attribute_word: OTHER_NAME, CONST or PACKED
                        if is_keyword(&w)
                            && !matches!(w.as_str(), "const" | "__const" | "__const__" | "__packed__")
                        {
                            return Err(self.err(format!("syntax error before '{}'", w)));
                        }
                        self.pos += 1;
                        let args = if self.eat_punct("(") {
                            let mut args = Vec::new();
                            if !self.at_punct(")") {
                                if matches!(
                                    w.as_str(),
                                    "aligned" | "__aligned__" | "packed" | "__packed__" | "section" | "__section__"
                                ) {
                                    loop {
                                        args.push(strip_parens(self.parse_assignment_expr()?));
                                        if !self.eat_punct(",") {
                                            break;
                                        }
                                    }
                                } else {
                                    // other attributes: dropped by C2C, but
                                    // their arguments are an
                                    // argument_expression_list (Parser.vy)
                                    // and Elab.elab_attr_arg elaborates every
                                    // argument that is not a bare identifier
                                    // `word(typedef_name, ...)`: the typedef
                                    // name taken as a variable (Parser.vy)
                                    if matches!(self.peek(), Tok::Ident(t) if self.is_typedef_name(t))
                                        && matches!(self.peek_at(1), Tok::Punct(","))
                                    {
                                        self.pos += 2;
                                    }
                                    loop {
                                        let a = self.parse_assignment_expr()?;
                                        if !matches!(a, Raw::Ident(..) | Raw::Str(_) | Raw::WideStr(..)) {
                                            self.elab_discard(&a)?;
                                        }
                                        if !self.eat_punct(",") {
                                            break;
                                        }
                                    }
                                }
                            }
                            self.expect_punct(")")?;
                            Some(args)
                        } else {
                            None
                        };
                        match w.as_str() {
                            "aligned" | "__aligned__" | "packed" | "__packed__" => {
                                self.enter_gcc_attr(&w, args, &mut out)?
                            }
                            "structreturn" | "__structreturn" => out.structreturn = true,
                            "unused" | "__unused__" => out.object_attr = true,
                            "section" | "__section__" => {
                                out.object_attr = true;
                                let sec = match args.as_deref() {
                                    Some([Raw::Str(b)]) => Some(b.clone()),
                                    _ => None,
                                };
                                if !out.sections.contains(&sec) {
                                    out.sections.push(sec);
                                }
                            }
                            _ => {}
                        }
                    }
                    if !self.eat_punct(",") {
                        break;
                    }
                }
                self.expect_punct(")")?;
                self.expect_punct(")")?;
                continue;
            }
            if self.at_ident("__packed__") && matches!(self.peek_at(1), Tok::Punct("(")) {
                // PACKED_ATTR
                self.pos += 2;
                let mut args = Vec::new();
                if !self.at_punct(")") {
                    loop {
                        args.push(strip_parens(self.parse_assignment_expr()?));
                        if !self.eat_punct(",") {
                            break;
                        }
                    }
                }
                self.expect_punct(")")?;
                self.enter_gcc_attr("__packed__", Some(args), &mut out)?;
                continue;
            }
            if self.at_ident("_Alignas") {
                // ALIGNAS_ATTR: an expression or a type name
                self.pos += 1;
                self.expect_punct("(")?;
                let n = if self.at_type_start() {
                    let t = self.parse_type_name()?;
                    Some(self.alignof(&t)?)
                } else {
                    let e = self.parse_assignment_expr()?;
                    if self.at_punct(",") {
                        return Err(self.err("_Alignas takes no more than 1 argument"));
                    }
                    match self.attr_int_arg(&e) {
                        Ok(Some(n)) => Some(n),
                        Ok(None) => return Err(self.err("bad _Alignas value")),
                        Err(e) => return Err(e),
                    }
                };
                self.expect_punct(")")?;
                if let Some(n) = n {
                    self.check_alignment(n)?;
                    out.align = max_align(out.align, Some(n));
                    out.std_align = max_align(out.std_align, Some(n));
                    out.std_alignas = true;
                }
                continue;
            }
            // (no `__declspec`, no asm label: `asm` is only a statement, Parser.vy 948)
            return Ok(out);
        }
    }

    /// `gvar_readonly` as computed by `C2C.convertGlobvar`: `const` among
    /// `Cutil.attributes_of_type` of the declared type (the top-level
    /// qualifiers, and those of the element type of an array), unless
    /// `volatile` is there too (the latter test is done at conversion).
    pub fn decl_readonly(ty: &Type) -> bool {
        ty.quals_of_type().konst
    }

    /// Parse declaration specifiers. Returns None-base if no type seen yet.
    pub fn parse_specs(&mut self) -> Result<Specs, PErr> {
        let mut specs = Specs::default();
        let mut seen_void = false;
        let mut seen_char = false;
        let mut seen_short = false;
        let mut n_long = 0;
        let mut seen_int = false;
        let mut seen_float = false;
        let mut seen_double = false;
        let mut seen_bool = false;
        let mut sign: Option<Sign> = None;
        let mut any = false;
        let mut comp_def: Option<(String, GAttrs)> = None;
        let mut enum_def = false;
        // Elab.elab_specifier (Elab.ml 701-860): the storage classes
        // and the list of type specifiers, checked below
        let mut tyspecs: Vec<u8> = Vec::new();
        let mut sto_seen = false;
        let mut td_seen = false;
        loop {
            let a = self.parse_attrs()?;
            specs.attrs.merge(a);
            let t = self.peek().clone();
            if let Tok::Ident(ref s) = t {
                match s.as_str() {
                    "typedef" => {
                        if td_seen {
                            return Err(self.err("multiple uses of 'typedef'"));
                        }
                        td_seen = true;
                    }
                    "extern" | "static" | "auto" | "register" => {
                        if sto_seen {
                            return Err(self.err("multiple storage classes in declaration specifier"));
                        }
                        sto_seen = true;
                    }
                    // typespec_rank (Elab.ml 633-644)
                    "void" => tyspecs.push(0),
                    "signed" | "__signed__" | "__signed" => tyspecs.push(1),
                    "unsigned" => tyspecs.push(2),
                    "char" => tyspecs.push(3),
                    "short" => tyspecs.push(4),
                    "long" => tyspecs.push(5),
                    "int" => tyspecs.push(6),
                    "float" => tyspecs.push(8),
                    "double" => tyspecs.push(9),
                    "_Bool" => tyspecs.push(10),
                    "struct" | "union" | "enum" => tyspecs.push(11),
                    n if !any && self.is_typedef_name(n) => tyspecs.push(11),
                    _ => {}
                }
            }
            match t {
                Tok::Ident(ref s) => {
                    let s = s.clone();
                    match s.as_str() {
                        "typedef" => {
                            specs.storage = Some(Storage::Typedef);
                            self.pos += 1;
                        }
                        "extern" => {
                            if !td_seen {
                                specs.storage = Some(Storage::Extern);
                            }
                            self.pos += 1;
                        }
                        "static" => {
                            if !td_seen {
                                specs.storage = Some(Storage::Static);
                            }
                            self.pos += 1;
                        }
                        "auto" => {
                            if !td_seen {
                                specs.storage = Some(Storage::Auto);
                            }
                            self.pos += 1;
                        }
                        "register" => {
                            if !td_seen {
                                specs.storage = Some(Storage::Auto);
                            }
                            specs.register = true;
                            self.pos += 1;
                        }
                        "inline" | "__inline__" | "__inline" => {
                            specs.inline = true;
                            self.pos += 1;
                        }
                        "const" | "__const__" | "__const" => {
                            specs.has_const = true;
                            self.pos += 1;
                        }
                        "volatile" | "__volatile__" | "__volatile" => {
                            specs.has_volatile = true;
                            self.pos += 1;
                        }
                        "_Atomic" => {
                            // CompCert's parser has no `_Atomic`
                            return Err(self.err("unsupported type qualifier `_Atomic`"));
                        }
                        "restrict" | "__restrict__" | "__restrict" => {
                            specs.has_restrict = true;
                            self.pos += 1;
                        }
                        "_Noreturn" => {
                            specs.noreturn = true;
                            self.pos += 1;
                        }
                        "__extension__" => {
                            self.pos += 1;
                        }
                        "void" => {
                            seen_void = true;
                            any = true;
                            self.pos += 1;
                        }
                        "char" => {
                            seen_char = true;
                            any = true;
                            self.pos += 1;
                        }
                        "short" => {
                            seen_short = true;
                            any = true;
                            self.pos += 1;
                        }
                        "int" => {
                            seen_int = true;
                            any = true;
                            self.pos += 1;
                        }
                        "long" => {
                            n_long += 1;
                            any = true;
                            self.pos += 1;
                        }
                        "float" => {
                            seen_float = true;
                            any = true;
                            self.pos += 1;
                        }
                        "double" => {
                            seen_double = true;
                            any = true;
                            self.pos += 1;
                        }
                        "_Bool" => {
                            seen_bool = true;
                            any = true;
                            self.pos += 1;
                        }
                        "signed" | "__signed__" | "__signed" => {
                            sign = Some(Sign::Signed);
                            any = true;
                            self.pos += 1;
                        }
                        "unsigned" => {
                            sign = Some(Sign::Unsigned);
                            any = true;
                            self.pos += 1;
                        }
                        "struct" | "union" => {
                            let is_union = s == "union";
                            self.pos += 1;
                            self.last_comp_def = None;
                            let ty = self.parse_composite(is_union)?;
                            comp_def = self.last_comp_def.take();
                            specs.ty = Some(ty);
                            any = true;
                        }
                        "enum" => {
                            self.pos += 1;
                            self.last_enum_def = false;
                            let (ty, tag) = self.parse_enum()?;
                            enum_def = self.last_enum_def;
                            specs.ty = Some(ty);
                            specs.enum_tag = tag;
                            any = true;
                        }
                        "_Float128" | "__float128" => {
                            return Err(self.err("unsupported type `_Float128`"));
                        }
                        _ => {
                            if !any && self.is_typedef_name(&s) {
                                specs.ty = Some(
                                    self.typedefs
                                        .get(&s)
                                        .ok_or_else(|| self.err(format!("unknown type name '{}'", s)))?
                                        .clone(),
                                );
                                specs.is_typedef_name = true;
                                specs.typedef_name = Some(s.clone());
                                specs.enum_tag = self.typedef_enum.get(&s).copied();
                                if let Some(&td) = self.typedef_ids.get(&s) {
                                    self.mark_ref(td);
                                }
                                any = true;
                                self.pos += 1;
                            } else if !any {
                                // Used as a type but not defined as
                                // such (the C parser's typedef-name
                                // token requirement; also what rejects
                                // implicit-int declarations).
                                return Err(self.err(format!(
                                    "identifier `{}` used as a type, but not defined as such",
                                    s
                                )));
                            } else {
                                break;
                            }
                        }
                    }
                }
                _ => break,
            }
        }
        specs.has_type_spec = specs.ty.is_some()
            || seen_void
            || seen_bool
            || seen_char
            || seen_short
            || n_long > 0
            || seen_int
            || seen_float
            || seen_double
            || sign.is_some();
        if td_seen && sto_seen {
            return Err(self.err("non-default storage class on 'typedef' definition"));
        }
        // declaration_specifiers and specifier_qualifier_list contain a
        // type specifier (Parser.vy 377-403)
        if tyspecs.is_empty() {
            return Err(self.err("syntax error: no type specifier"));
        }
        {
            tyspecs.sort();
            const OK: &[&[u8]] = &[
                &[0], &[10], &[3], &[1, 3], &[2, 3],
                &[4], &[1, 4], &[4, 6], &[1, 4, 6], &[2, 4], &[2, 4, 6],
                &[], &[6], &[1], &[1, 6], &[2], &[2, 6],
                &[5], &[1, 5], &[5, 6], &[1, 5, 6], &[2, 5], &[2, 5, 6],
                &[5, 5], &[1, 5, 5], &[5, 5, 6], &[1, 5, 5, 6], &[2, 5, 5], &[2, 5, 5, 6],
                &[8], &[9], &[5, 9], &[11],
            ];
            if !OK.contains(&tyspecs.as_slice()) {
                return Err(self.err("illegal combination of type specifiers"));
            }
        }
        if specs.ty.is_none() {
            let sg = sign.unwrap_or(Sign::Signed);
            specs.ty = Some(if seen_void {
                t_void()
            } else if seen_bool {
                t_bool()
            } else if seen_char {
                if sign == Some(Sign::Unsigned) {
                    t_uchar()
                } else if sign == Some(Sign::Signed) {
                    // Elab's ISChar, distinct from IChar (`Attr::ekind`)
                    t_int(IntSize::I8, Sign::Signed).with_kind()
                } else {
                    t_char()
                }
            } else if seen_short {
                if sg == Sign::Unsigned {
                    t_ushort()
                } else {
                    t_short()
                }
            } else if seen_float {
                t_float()
            } else if seen_double {
                if n_long > 0 {
                    if self.opts.flongdouble {
                        // Elab's FLongDouble (`Attr::ekind`)
                        t_double().with_kind()
                    } else {
                        return Err(self.err("unsupported type `long double`"));
                    }
                } else {
                    t_double()
                }
            } else if n_long >= 2 {
                // Elab's ILongLong / IULongLong (`Attr::ekind`)
                Type::Long(sg, Attr::none()).with_kind()
            } else if n_long == 1 {
                t_long(sg)
            } else if seen_int || sign.is_some() {
                if sg == Sign::Unsigned {
                    t_uint()
                } else {
                    t_int32()
                }
            } else {
                // implicit int (K&R) -- CompCert accepts in old style?
                t_int32()
            });
            // CompCert represents long and long long alike (Tlong, 64 bits)
            if n_long >= 1 && !seen_double && (seen_int || sign.is_some() || n_long > 0) {
                if seen_char || seen_short || seen_bool || seen_void || seen_float {
                    // already handled
                }
            }
        } else if n_long > 0 && seen_double {
            // long double handled above via specs.ty? no, composite/enum path
        }
        // `long int` etc: if base was set only by sign, n_long handled above.
        // Fix the case `unsigned long` where seen_int=false:
        if (n_long >= 1) && specs.ty == Some(t_int32()) && sign.is_some() {
            // fallthrough already t_long via branch? branch used n_long first
        }
        // Elab.elab_specifier: the qualifiers of the specifier list
        // qualify the specified type (`add_attributes_type`; through a
        // typedef name, `Cutil.unroll` adds them to the definition the
        // same way, so arrays pass them to their element type).
        let q = Quals { volatile: specs.has_volatile, konst: specs.has_const, restrict: false };
        specs.ty = specs.ty.take().map(|t| t.add_quals(q));
        // Elab.elab_specifier, restrict_check (Elab.ml 736-741)
        if specs.has_restrict {
            match &specs.ty {
                Some(Type::Ptr(el, _)) if matches!(**el, Type::Fun(..)) => {
                    return Err(self.err("pointer to function type may not be 'restrict' qualified"));
                }
                Some(Type::Ptr(..)) => {}
                _ => return Err(self.err("restrict requires a pointer type")),
            }
        }
        // Elab.elab_specifier, get_definition_attrs: the struct-related
        // attributes (`packed`) go to the struct/union/enum, and so do
        // the name-related ones (`aligned`) when it is defined here; the
        // others stay for the declared names
        let struct_attrs = GAttrs {
            packed: specs.attrs.packed.take(),
            packed_args: std::mem::take(&mut specs.attrs.packed_args),
            ..GAttrs::default()
        };
        // (`_Alignas` is `Attr_object`: it stays for the declared names)
        if let Some((name, mut def)) = comp_def {
            def.merge(struct_attrs);
            def.align = max_align(def.align, specs.attrs.galign.take());
            specs.attrs.align = specs.attrs.std_align;
            self.finalize_composite_attrs(&name, def)?;
        } else if enum_def {
            // to the enum's definition (`ei_attr`), which C2C does not
            // convert but Elab's layout counts
            let ea = max_align(self.last_enum_lead_align.take(), specs.attrs.galign.take());
            if let (Some(n), Some(tag)) = (ea, specs.enum_tag) {
                let l = log2(n) as u8;
                self.enum_ealign.insert(tag, l);
                if let Some(t) = specs.ty.take() {
                    let mut a = t.attr();
                    a.ealign = Some(l);
                    specs.ty = Some(t.with_attr(a));
                }
            }
            specs.attrs.align = specs.attrs.std_align;
        }
        Ok(specs)
    }

    /// The attributes of a struct or union definition: `packed`
    /// (PackedStructs.transf_composite, Cutil.packing_parameters and
    /// composite_info_def; C2C.convertCompositedef rejects a packed
    /// composite left untransformed: a union, or without
    /// `-fpacked-structs`) and `aligned` (the composite's `attr_alignas`,
    /// C2C.convertAttr), then the layout again (Ctypes).
    fn finalize_composite_attrs(&mut self, name: &str, def: GAttrs) -> Result<(), PErr> {
        if let Some(c) = self.composites.get(name).map(|i| i.def.clone()) {
            // Cutil.packing_parameters: one `packed` attribute only
            let (mfa, msa) = match def.packed {
                Some((n, p, _)) if def.packed_args.len() <= 1 => (n, p),
                _ => (0, 0),
            };
            let ci = self.elab_composite_info(&c, mfa, msa, def.align.unwrap_or(0));
            self.elab_ci.insert(name.to_string(), ci);
        }
        if def.align.is_none() && def.packed.is_none() {
            return Ok(());
        }
        let mut c = match self.composites.get(name) {
            Some(i) => i.def.clone(),
            None => return Ok(()),
        };
        // errors of passes after Cleanup: only for a surviving composite
        let defer = |p: &mut Parser, msg: &str| {
            let e = p.err(msg).render();
            p.comp_errors.insert(name.to_string(), e);
        };
        if let Some((mfa, msa, swapped)) = def.packed {
            // PackedStructs.transf_composite (structs only)
            if def.packed_args.len() > 1 && !c.is_union && self.opts.fpacked_structs {
                defer(self, "multiple __packed__ attributes");
                return Ok(());
            }
            if !self.opts.fpacked_structs || c.is_union {
                defer(self, "unsupported feature: packed struct (consider adding option [-fpacked-structs])");
                return Ok(());
            }
            if swapped {
                // (a known rejection: the reference accepts it; README)
                defer(
                    self,
                    "unsupported feature: byte-swapped packed structs (`packed(n, p, 1)`, \
                     CompCert's PackedStructs byte-swapping extension) are not supported by this exporter",
                );
                return Ok(());
            }
            if mfa != 0 && c.members.iter().any(|m| matches!(m, Member::Bitfield(..))) {
                defer(self, "bit fields in packed structs are not supported");
                return Ok(());
            }
            let natural = self.composites.get(name).map(|i| i.align).unwrap_or(1);
            if mfa != 0 {
                let mut ms = Vec::new();
                for m in &c.members {
                    match m {
                        Member::Bitfield(..) => unreachable!(),
                        Member::Plain(n, t) => {
                            // (PackedStructs.transf_field_decl: Elab's
                            // `Cutil.alignof` of the member type)
                            let al = match self.elab_alignof_ps(t) {
                                Some(a) => a,
                                None => self.alignof(t)?,
                            };
                            ms.push(Member::Plain(n.clone(), set_alignas(t, al.min(mfa))));
                        }
                    }
                }
                c.members = ms;
            }
            if msa != 0 {
                // Cutil.composite_info_def (PackedStructs.transf_struct_decl):
                // an `aligned` attribute takes precedence; else Elab's
                // natural alignment, at most `mfa`, at least `msa`
                let ci_align = self.elab_ci.get(name).and_then(|ci| ci.align);
                let al = match def.align {
                    _ if ci_align.is_some() => ci_align.unwrap(),
                    Some(a) if a > 0 => a,
                    _ => {
                        let mut a = natural;
                        if mfa > 0 && a > mfa {
                            a = mfa;
                        }
                        if a < msa {
                            a = msa;
                        }
                        a
                    }
                };
                c.attr = add_align(&Type::Struct(String::new(), c.attr.clone()), Some(al)).attr();
            }
        }
        if def.align.is_some() {
            c.attr = add_align(&Type::Struct(String::new(), c.attr.clone()), def.align).attr();
        }
        if def.packed.is_some() {
            // PackedStructs' environment: the transformed definition
            let aa = c.attr.alignas.map_or(0, |l| 1i128 << l);
            let ci = self.elab_composite_info_in(&c, 0, 0, aa, true);
            self.elab_ci_ps.insert(name.to_string(), ci);
        }
        let info = self.compute_layout_bits(&c)?;
        self.composites.insert(name.to_string(), info);
        Ok(())
    }

    /// `alignas_attribute (attributes_of_type t)`: the alignment
    /// attributes of a type, of its array element types and of its
    /// composite's definition (0: none).
    pub fn elab_attr_align(&self, t: &Type) -> i128 {
        // (`alignas_attribute`, the largest; for an enumeration, its
        // definition's attributes too)
        let own = match t {
            Type::Void(_) | Type::Fun(..) => 0,
            _ => {
                let a = t.attr();
                a.alignas.max(a.ealign).map_or(0, |l| 1i128 << l)
            }
        };
        match t {
            Type::Array(el, _, _) => own.max(self.elab_attr_align(el)),
            Type::Struct(id, _) | Type::Union(id, _) => own.max(self.elab_ci.get(id).map_or(0, |c| c.attr_align)),
            _ => own,
        }
    }

    /// `Cutil.alignof`.
    pub fn elab_alignof(&self, t: &Type) -> Option<i128> {
        let a = self.elab_attr_align(t);
        if a > 0 {
            return Some(a);
        }
        match t {
            Type::Array(el, _, _) => self.elab_alignof(el),
            Type::Struct(id, _) | Type::Union(id, _) => match self.elab_ci.get(id) {
                Some(c) => c.align,
                None => self.composites.get(id).filter(|c| c.complete).map(|c| c.align),
            },
            Type::Void(_) | Type::Fun(..) => Some(1),
            _ => self.alignof(&t.noattr()).ok(),
        }
    }

    /// `Cutil.sizeof`.
    pub fn elab_sizeof(&self, t: &Type) -> Option<i128> {
        match t {
            // (an array of unknown size has none)
            Type::Array(_, _, a) if a.ekind => None,
            Type::Array(el, n, _) => {
                let s = self.elab_sizeof(el)?;
                n.to_i128().map(|n| n * s)
            }
            Type::Struct(id, _) | Type::Union(id, _) => match self.elab_ci.get(id) {
                Some(c) => c.size,
                None => self.composites.get(id).filter(|c| c.complete).map(|c| c.size),
            },
            _ => self.sizeof(t).ok(),
        }
    }

    /// Elab's `sizeof`/`_Alignof` as Ceval folds them (integer constant
    /// expressions), else the Csyntax ones.
    pub fn elab_sizeof_or(&self, t: &Type) -> Result<i128, PErr> {
        match self.elab_sizeof(t) {
            Some(s) => Ok(s),
            None => self.sizeof(t),
        }
    }
    pub fn elab_alignof_or(&self, t: &Type) -> Result<i128, PErr> {
        match self.elab_alignof(t) {
            Some(a) => Ok(a),
            None => self.alignof(t),
        }
    }

    /// `Cutil.composite_info_def` with `sizeof_layout_struct` (the
    /// offsets of `struct_layout`): Elab's layout, which counts the
    /// `packed` parameters whatever `-fpacked-structs`, caps member
    /// alignments at the maximal field alignment, and takes the
    /// alignment attributes of a member's type and of its composite.
    fn elab_composite_info(&self, c: &Composite, mfa: i128, msa: i128, attr_align: i128) -> ElabCi {
        self.elab_composite_info_in(c, mfa, msa, attr_align, false)
    }

    /// `Cutil.alignof` in PackedStructs' environment, where the earlier
    /// packed structs are transformed (`elab_ci_ps`).
    pub fn elab_alignof_ps(&self, t: &Type) -> Option<i128> {
        let ci = |id: &String| self.elab_ci_ps.get(id).or_else(|| self.elab_ci.get(id));
        fn attr_align(p: &Parser, t: &Type) -> i128 {
            let own = match t {
                Type::Void(_) | Type::Fun(..) => 0,
                _ => {
                    let a = t.attr();
                    a.alignas.max(a.ealign).map_or(0, |l| 1i128 << l)
                }
            };
            match t {
                Type::Array(el, _, _) => own.max(attr_align(p, el)),
                Type::Struct(id, _) | Type::Union(id, _) => {
                    own.max(p.elab_ci_ps.get(id).or_else(|| p.elab_ci.get(id)).map_or(0, |c| c.attr_align))
                }
                _ => own,
            }
        }
        let a = attr_align(self, t);
        if a > 0 {
            return Some(a);
        }
        match t {
            Type::Array(el, _, _) => self.elab_alignof_ps(el),
            Type::Struct(id, _) | Type::Union(id, _) => match ci(id) {
                Some(c) => c.align,
                None => self.composites.get(id).filter(|c| c.complete).map(|c| c.align),
            },
            Type::Void(_) | Type::Fun(..) => Some(1),
            _ => self.alignof(&t.noattr()).ok(),
        }
    }

    fn elab_composite_info_in(&self, c: &Composite, mfa: i128, msa: i128, attr_align: i128, ps: bool) -> ElabCi {
        // a member's type, alignment and size; bit-fields: their width
        let member = |m: &Member| -> (String, Option<i128>, Option<i128>, Option<i128>, bool) {
            match m {
                Member::Plain(n, t) => (
                    n.clone(),
                    if ps { self.elab_alignof_ps(t) } else { self.elab_alignof(t) },
                    self.elab_sizeof(t),
                    None,
                    t.is_unsized_array(),
                ),
                Member::Bitfield(n, sz, _, at, w, _) => {
                    let s = match sz {
                        IntSize::I8 | IntSize::IBool => 1,
                        IntSize::I16 => 2,
                        IntSize::I32 => 4,
                    };
                    // (`Cutil.alignof` of the type: an enumeration's
                    // definition attributes too)
                    let a = at.alignas.max(at.ealign).map_or(s, |l| 1i128 << l);
                    (n.clone(), Some(a), Some(s), Some(w.to_i128().unwrap_or(0)), false)
                }
            }
        };
        let ms: Vec<_> = c.members.iter().map(member).collect();
        // Cutil.alignof_struct_union: over the named members
        let natural = ms.iter().filter(|m| !m.0.is_empty()).try_fold(1i128, |acc, m| m.1.map(|a| acc.max(a)));
        let align = if attr_align > 0 {
            Some(attr_align)
        } else if c.is_union {
            natural
        } else {
            natural.map(|a| {
                let a = if mfa > 0 && a > mfa { mfa } else { a };
                if msa > 0 && a < msa { msa } else { a }
            })
        };
        let mut offsets = Vec::new();
        let size = if c.is_union {
            ms.iter().try_fold(0i128, |acc, m| m.2.map(|s| acc.max(s)))
        } else {
            let align_bits = |pos: i128, a: i128| align_up(pos, 8 * if mfa > 0 && a > mfa { mfa } else { a });
            let mut pos = 0i128;
            let mut ok = true;
            let n = ms.len();
            for (i, (name, a, s, w, flex)) in ms.iter().enumerate() {
                if i + 1 == n && *flex {
                    match a {
                        Some(a) => {
                            pos = align_bits(pos, *a);
                            offsets.push((name.clone(), pos / 8));
                        }
                        None => ok = false,
                    }
                    break;
                }
                let (Some(a), Some(s)) = (a, s) else {
                    ok = false;
                    break;
                };
                match w {
                    None => {
                        pos = align_bits(pos, *a);
                        offsets.push((name.clone(), pos / 8));
                        pos += s * 8;
                    }
                    Some(width) => {
                        let curr = pos / (a * 8) * (a * 8);
                        let next = curr + s * 8;
                        pos = if *width <= 0 {
                            align_up(pos, a * 8)
                        } else if pos + width <= next {
                            pos + width
                        } else {
                            next + width
                        };
                    }
                }
            }
            if ok { Some((pos + 7) / 8) } else { None }
        };
        let size = match (size, align) {
            (Some(s), Some(a)) => Some(align_up(s, a)),
            _ => None,
        };
        ElabCi { size, align, attr_align, offsets }
    }

    fn parse_composite(&mut self, is_union: bool) -> Result<Type, PErr> {
        let kw_attrs = self.parse_attrs()?;
        let tag: Option<String> = match self.peek().clone() {
            Tok::Ident(s) if !is_keyword(&s) => {
                self.pos += 1;
                Some(s)
            }
            _ => None,
        };
        // Elab.elab_struct_or_union: an enumeration tag of the current
        // scope
        if let Some(t) = &tag {
            if matches!(self.lookup_tag(&enum_tag_key(t)), Some((_, true))) {
                return Err(self.err(format!("'{}' redeclared as different kind of symbol", t)));
            }
        }
        if self.eat_punct("{") {
            // Elab.enter_composite happens before the members are
            // elaborated; an anonymous composite's printed name is
            // `_<stamp>` (Rename.name_of_ident).
            // Elab.elab_struct_or_union: a tag bound in the current
            // scope is completed (or redefined: error); otherwise the
            // definition enters a fresh composite in this scope
            let key = match &tag {
                Some(t) => t.clone(),
                None => {
                    self.gensym += 1;
                    format!("_{}", self.gensym)
                }
            };
            let cid = match &tag {
                Some(t) => match self.lookup_tag(t) {
                    Some((id, true)) => {
                        self.check_tag_kind(id, is_union, t)?;
                        id
                    }
                    _ => self.enter_tag(t),
                },
                None => {
                    let id = self.new_id(&key);
                    self.anon_stamped.push((id, self.gensym));
                    id
                }
            };
            let name = id_str(cid);
            self.mark_ref(cid);
            if tag.is_none() {
                self.untagged_comps.insert(name.clone());
            }
            // Elab: a composite already complete in this scope cannot
            // be redefined here.
            if let Some(info) = self.composites.get(&name) {
                if info.complete
                    && self.is_cur_scope(self.comp_def_depth.get(&name).copied().unwrap_or(u64::MAX))
                    && tag.is_some()
                {
                    return Err(self.err(format!(
                        "redefinition of {} '{}'",
                        if is_union { "union" } else { "struct" },
                        key
                    )));
                }
            }
            self.push_ctx(cid);
            let n_flex = self.cur_flex.len();
            let members = self.parse_members(is_union)?;
            let flex = self.cur_flex.split_off(n_flex);
            // Elab.elab_struct_or_union_info (Elab.ml 1150-1175): an
            // array of unknown size only as the last member of a struct
            // with other members; no empty union
            for (i, m) in members.iter().enumerate() {
                if let Member::Plain(n, _) = m {
                    if flex.contains(n) {
                        if is_union || i + 1 != members.len() {
                            return Err(self.err(format!("member '{}' has incomplete type", n)));
                        }
                        if members.len() == 1 {
                            return Err(self.err(format!(
                                "flexible array member '{}' not allowed in otherwise empty struct",
                                n
                            )));
                        }
                    }
                }
            }
            if is_union && members.is_empty() {
                return Err(self.err("empty union is a GNU extension"));
            }
            for m in flex {
                self.flex_members.insert((name.clone(), m));
            }
            // Elab.elab_struct_or_union_info: duplicate member names,
            // the members of anonymous members included
            {
                fn names(p: &Parser, ms: &[Member], acc: &mut Vec<String>) -> Option<String> {
                    for m in ms {
                        match m {
                            Member::Plain(n, Type::Struct(t, _) | Type::Union(t, _))
                                if n.starts_with("<anon>_") =>
                            {
                                let inner = p.composites.get(t).map(|i| i.def.members.clone());
                                if let Some(d) = names(p, &inner.unwrap_or_default(), acc) {
                                    return Some(d);
                                }
                            }
                            Member::Plain(n, _) | Member::Bitfield(n, ..) if !n.is_empty() => {
                                if acc.contains(n) {
                                    return Some(n.clone());
                                }
                                acc.push(n.clone());
                            }
                            _ => {}
                        }
                    }
                    None
                }
                if let Some(d) = names(self, &members, &mut Vec::new()) {
                    return Err(self.err(format!("duplicate member '{}'", d)));
                }
            }
            self.pop_ctx();
            if tag.is_some() {
                let d = self.cur_scope();
                self.comp_def_depth.insert(name.clone(), d);
            }
            self.expect_punct("}")?;
            let def = Composite {
                id: name.clone(),
                is_union,
                members,
                attr: Attr::none(),
            };
            let info = self.compute_layout_bits(&def)?;
            if !self.comp_order.iter().any(|n| n == &name) {
                self.comp_order.push(name.clone());
            }
            self.composites.insert(name.clone(), info);
            self.last_comp_def = Some((name.clone(), kw_attrs));
            Ok(if is_union {
                Type::Union(name, Attr::none())
            } else {
                Type::Struct(name, Attr::none())
            })
        } else {
            let tagname = tag.ok_or_else(|| self.err("expected struct/union tag"))?;
            // Elab.elab_struct_or_union: a reference to the visible
            // binding, except that a declaration `struct S;` alone (no
            // declarator: `only`) declares a new incomplete composite
            // when `S` is bound in an outer scope; an unbound tag is
            // entered, incomplete (one stamp)
            let only = self.at_punct(";");
            let cid = match self.lookup_tag(&tagname) {
                Some((id, cur)) if cur || !only => {
                    self.check_tag_kind(id, is_union, &tagname)?;
                    id
                }
                _ => self.enter_tag(&tagname),
            };
            let name = id_str(cid);
            self.mark_ref(cid);
            if !self.composites.contains_key(&name) {
                self.composites.insert(
                    name.clone(),
                    CompInfo {
                        def: Composite {
                            id: name.clone(),
                            is_union,
                            members: vec![],
                            attr: Attr::none(),
                        },
                        size: 0,
                        align: 1,
                        offsets: vec![],
                        complete: false,
                    },
                );
            }
            Ok(if is_union {
                Type::Union(name, Attr::none())
            } else {
                Type::Struct(name, Attr::none())
            })
        }
    }

    /// "use of '%s' with tag type that does not match previous
    /// declaration" (struct vs union).
    fn check_tag_kind(&self, id: usize, is_union: bool, tag: &str) -> Result<(), PErr> {
        match self.composites.get(&id_str(id)) {
            Some(c) if c.def.is_union != is_union => Err(self.err(format!(
                "use of '{}' with tag type that does not match previous declaration",
                tag
            ))),
            _ => Ok(()),
        }
    }

    fn parse_members(&mut self, _is_union: bool) -> Result<Vec<Member>, PErr> {
        let mut members = Vec::new();
        // struct_declaration_list (Parser.vy): no empty declaration
        while !self.at_punct("}") && *self.peek() != Tok::Eof {
            if self.eat_ident("_Static_assert") {
                self.parse_static_assert()?;
                continue;
            }
            // GNU anonymous struct/union member
            let specs = self.parse_specs()?;
            if specs.has_storage_or_funspec() {
                return Err(self.err("syntax error: storage class or function specifier in a member declaration"));
            }
            let base = specs.ty.clone().unwrap_or(t_int32());
            // member with no declarator: an anonymous struct or union
            // member (C11 6.7.2.1p13), named `<anon>_N` by
            // Elab.elab_struct_or_union_info; otherwise "declaration
            // does not declare anything" (Elab.elab_field_group)
            if self.at_punct(";") {
                self.pos += 1;
                if let Some(Type::Struct(n, _) | Type::Union(n, _)) = &specs.ty {
                    if !specs.is_typedef_name && self.untagged_comps.contains(n) {
                        let k = members
                            .iter()
                            .filter(|m| matches!(m, Member::Plain(x, _) if x.starts_with("<anon>_")))
                            .count();
                        // (the specifiers' `_Alignas`, `Attr_object`,
                        // stays with the member: its type, as for a
                        // named one)
                        let mty = self.checked_decl_type(&specs, &Decl::Ident(None))?;
                        members.push(Member::Plain(format!("<anon>_{}", k), mty));
                    }
                }
                continue;
            }
            loop {
                let decl = self.parse_declarator(true, true)?;
                // struct_declarator: a declarator, or `declarator? :
                // width` (Parser.vy)
                if decl_name(&decl).is_none() && !self.at_punct(":") {
                    return Err(self.err("syntax error: member declarator without a name"));
                }
                let name = decl_name(&decl).unwrap_or_default();
                let mut mty = self.checked_decl_type(&specs, &decl)?;
                // Elab.elab_bitfield (Elab.ml 1076-1098) and check_bitfield
                // (Elab.ml 664-690)
                if self.at_punct(":") && !matches!(mty, Type::Int(..)) {
                    return Err(self.err(format!(
                        "the type of bit-field '{}' must be an integer type no bigger than 'int'",
                        name
                    )));
                }
                if self.at_punct(":") && (specs.attrs.std_alignas || decl_attrs(&decl).std_alignas) {
                    return Err(self.err(format!("alignment specified for bit-field '{}'", name)));
                }
                if self.eat_punct(":") {
                    let wraw = self.parse_assignment_expr()?;
                    let w = self.integer_expr(&wraw, "bit-field width not an integer constant")?;
                    let max = match &mty {
                        Type::Int(IntSize::IBool | IntSize::I8, _, _) => 8,
                        Type::Int(IntSize::I16, _, _) => 16,
                        _ => 32,
                    };
                    if w.signum() < 0 {
                        return Err(self.err(format!("bit-field '{}' has negative width", name)));
                    }
                    if w.to_i128().unwrap_or(i128::MAX) > max {
                        return Err(self.err(format!("size of bit-field '{}' exceeds its type", name)));
                    }
                    if w.is_zero() && !name.is_empty() {
                        return Err(self.err(format!("named bit-field '{}' has zero width", name)));
                    }
                    let (sz, mut sg) = match &mty {
                        Type::Int(s, g, _) => (*s, *g),
                        Type::Long(g, _) => (IntSize::I32, *g),
                        _ => (IntSize::I32, Sign::Signed),
                    };
                    // C2C.convertTyp ?bitwidth (C2C.ml 517-534): an
                    // enumeration bitfield is unsigned if all the
                    // enumerators fit unsigned in the width, signed
                    // otherwise (Cutil.int_representable)
                    if let (Some(tag), Decl::Ident(_)) = (specs.enum_tag, &decl) {
                        if let Some(vals) = self.enum_members.get(&tag) {
                            let wv = w.to_i128().unwrap_or(0);
                            let fits_unsigned = wv >= 64
                                || vals.iter().all(|v| {
                                    let v = v.to_i128().unwrap_or(-1);
                                    v >= 0 && v < (1i128 << wv.clamp(0, 63))
                                });
                            sg = if fits_unsigned { Sign::Unsigned } else { Sign::Signed };
                        }
                    }
                    let _ = &mut mty;
                    // C2C.convertField: the padding flag is `name = ""`;
                    // the attribute is that of the converted type
                    let pad = name.is_empty();
                    members.push(Member::Bitfield(name, sz, sg, mty.attr(), w, pad));
                } else {
                    // Elab.elab_struct_or_union_info: no member of
                    // function type
                    if matches!(mty, Type::Fun(..)) {
                        return Err(self.err(format!("field '{}' declared as a function", name)));
                    }
                    // (Elab's flexible member is syntactically `[]`: an
                    // array of unknown size through a typedef is an
                    // incomplete member)
                    if mty.is_unsized_array() && decl_is_ident(&decl) {
                        return Err(self.err(format!("member '{}' has incomplete type", name)));
                    }
                    if matches!(first_array_size(&decl), Some(None)) || mty.is_unsized_array() {
                        self.cur_flex.push(name.clone());
                    }
                    members.push(Member::Plain(name, mty));
                }
                if !self.eat_punct(",") {
                    break;
                }
            }
            self.expect_punct(";")?;
        }
        Ok(members)
    }

    /// Record whether the typedef `name` stands for an enumeration type
    /// (a plain declarator over an enumeration specifier).
    fn note_typedef_enum(&mut self, name: &str, decl: &Decl, specs: &Specs) {
        match (specs.enum_tag, decl) {
            (Some(tag), Decl::Ident(_)) => {
                self.typedef_enum.insert(name.to_string(), tag);
            }
            _ => {
                self.typedef_enum.remove(name);
            }
        }
    }

    fn parse_enum(&mut self) -> Result<(Type, Option<usize>), PErr> {
        // (the attributes after `enum` go to its definition: `ei_attr`)
        let lead = self.parse_attrs()?;
        self.last_enum_lead_align = lead.galign;
        let tag: Option<String> = match self.peek().clone() {
            Tok::Ident(s) if !is_keyword(&s) => {
                self.pos += 1;
                Some(s)
            }
            _ => None,
        };
        // (enum_specifier: a tag or a list)
        if tag.is_none() && !self.at_punct("{") {
            return Err(self.err("syntax error after 'enum': ill-formed enumeration specifier"));
        }
        let mut enum_tag = None;
        if let Some(t) = &tag {
            // Elab.elab_enum: a struct or union tag of the current scope
            if matches!(self.lookup_tag(t), Some((_, true))) {
                return Err(self.err(format!("'{}' redeclared as different kind of symbol", t)));
            }
            // (enumeration tags are scoped, `Env.env_enum`; a definition
            // of a tag of the current scope is an error)
            let bound = self.lookup_tag(&enum_tag_key(t));
            if matches!(bound, Some((_, true))) && self.at_punct("{") {
                return Err(self.err(format!("redefinition of 'enum {}'", t)));
            }
            if let Some((tid, _)) = bound {
                enum_tag = Some(tid);
                if !self.at_punct("{") {
                    // (a definition shadowing an outer tag does not
                    // reference it)
                    self.mark_ref(tid);
                    let mut ty = t_int32();
                    if let Some(&ea) = self.enum_ealign.get(&tid) {
                        let mut a = ty.attr();
                        a.ealign = Some(ea);
                        ty = ty.with_attr(a);
                    }
                    return Ok((ty, enum_tag));
                }
            } else if !self.at_punct("{") {
                // Elab.elab_enum (Elab.ml 1282-1287): no forward
                // declaration of an enumeration
                return Err(self.err(format!("unbound enum '{}'", t)));
            }
        }
        if self.eat_punct("{") {
            self.last_enum_def = true;
            self.gensym += 1; // Env.enter_enum
            let tag_base = match &tag {
                Some(t) => t.clone(),
                None => format!("_{}", self.gensym),
            };
            let tag_id = self.new_id(&tag_base);
            if tag.is_none() {
                self.anon_stamped.push((tag_id, self.gensym));
            }
            self.push_ctx(tag_id);
            let mut consts = Vec::new();
            let mut values = Vec::new();
            let mut next = BigInt::zero();
            loop {
                if self.eat_punct("}") {
                    break;
                }
                let name_pos = self.pos as u32;
                let name = self.ident_name()?;
                // Elab.elab_enum_item: an identifier of the same block
                // scope ("redeclared as different kind of symbol")
                // (also an enumerator, a typedef, or at file scope a
                // variable or function, of the same scope)
                let sid = self.cur_scope();
                // (a parameter list is a scope of its own)
                let file_scope = self.scopes.is_empty() && self.proto_depth == 0;
                let same_scope_typedef = if file_scope {
                    self.typedefs.contains_key(&name)
                } else {
                    self.local_typedefs.contains(&(sid, name.clone()))
                };
                // (the outermost block of a function body shares the
                // parameters' scope)
                let param_clash = self.param_scope_clash(&name);
                // (Env.in_current_scope compares stamps: a block `extern`
                // of an older file-scope identifier is not of this scope)
                let start = self.scope_start.last().copied().unwrap_or(0);
                let local_clash = self
                    .scopes
                    .last()
                    .and_then(|m| m.get(&name))
                    .map_or(false, |(a, _)| id_of(a).map_or(true, |i| i >= start));
                if param_clash
                    || local_clash
                    || self.enum_consts.last().map_or(false, |m| m.contains_key(&name))
                    || same_scope_typedef
                    || (file_scope
                        && self.global_types.contains_key(&name)
                        && (!self.predeclared.contains(&name) || name.starts_with("__builtin_")))
                {
                    return Err(self.err(format!("'{}' redeclared as different kind of symbol", name)));
                }
                self.gensym += 1; // Env.enter_enum_item
                let cid = self.new_id(&name);
                consts.push(cid);
                if self.eat_punct("=") {
                    // (Elab.elab_enum_item: the value's environment is
                    // local to the item)
                    let em = (self.enum_log.len(), self.tag_bind.len());
                    let raw = self.parse_assignment_expr();
                    let v = raw.and_then(|raw| self.integer_expr(&raw, "value of enumerator is not an integer constant"));
                    self.drop_element_env(em.0, em.1);
                    next = v?;
                }
                values.push(next.clone());
                // declare_varname(enumerator): after its value
                self.declare_varname(&name);
                let level = self.enum_consts.len() - 1;
                self.enum_decl_pos.insert(cid, name_pos);
                let prev = self.enum_consts.last_mut().unwrap().insert(name.clone(), (next.clone(), cid));
                self.enum_log.push((level, name, prev));
                next = next.add(&BigInt::one());
                if !self.eat_punct(",") {
                    self.expect_punct("}")?;
                    break;
                }
                if self.at_punct("}") {
                    self.pos += 1;
                    break;
                }
            }
            self.pop_ctx();
            self.enum_members.insert(tag_id, values);
            // Env.enter_enum after the members (Elab.ml 1297-1299): the
            // tag is unbound inside its own definition
            if let Some(t) = &tag {
                let sid = self.cur_scope();
                self.tag_bind.push((sid, enum_tag_key(t), tag_id));
            }
            enum_tag = Some(tag_id);
            self.events.push(RnEvent::EnumDef { tag: tag_id, consts });
            // the specifier's type is `TEnum`: what uses it references
            // the enumeration (Cleanup), as a reference to its tag does
            self.mark_ref(tag_id);
        }
        Ok((t_int32(), enum_tag))
    }

    /// A redeclaration of a file-scope identifier: Elab's
    /// `combine_toplevel_definitions` rejects types whose qualifiers
    /// differ (`combine_types AttrCompat`).  Returns the type the
    /// identifier has afterwards in the environment, as far as the
    /// qualifiers are concerned (function parameters: united).
    /// A file-scope declaration of a builtin or helper name not yet
    /// redeclared: the builtin's binding is forgotten (see
    /// `predeclared`).
    fn shadow_predeclared(&mut self, name: &str) {
        if self.predeclared.remove(name) {
            self.global_types.remove(name);
        }
    }

    fn redecl_type(&self, name: &str, ty: &Type) -> Result<Type, PErr> {
        if self.predeclared.contains(name) {
            // a block-scope `extern` declaration of a builtin: not in
            // `top_environment`, no combination
            return Ok(ty.clone());
        }
        let refined = self.top_refined.get(name).map(|t| (t.clone(), Storage::Extern));
        match refined.as_ref().or_else(|| self.global_types.get(name)).or_else(|| self.top_extra.get(name)) {
            None => Ok(ty.clone()),
            Some((old, _)) => {
                // Elab.combine_toplevel_definitions: `combine_types
                // AttrCompat` must succeed (kinds, sizes, prototypes;
                // the qualifiers just below)
                if !elab_compatible(old, ty) {
                    return Err(self.err(format!(
                        "redefinition of '{}' with a different type",
                        name
                    )));
                }
                if quals_mismatch(old, ty, false) {
                    return Err(self.err(format!(
                        "redefinition of '{}' with a different type (qualifiers)",
                        name
                    )));
                }
                combine_unproto(old, ty)
                    .map(|t| combine_deep(old, &t))
                    .map(|t| union_param_quals(&t, old))
                    .ok_or_else(|| {
                        self.err(format!("redefinition of '{}' with a different type", name))
                    })
            }
        }
    }

    fn at_qualifier(&self) -> bool {
        matches!(self.peek(), Tok::Ident(s) if QUALIFIERS.contains(&s.as_str()))
    }

    /// A list of type qualifiers (and GCC attributes) after `*` or `[`.
    fn parse_decl_quals(&mut self) -> Result<(Quals, GAttrs), PErr> {
        let mut q = Quals::default();
        let mut attrs = GAttrs::default();
        loop {
            attrs.merge(self.parse_attrs()?);
            match self.peek() {
                Tok::Ident(s) if QUALIFIERS.contains(&s.as_str()) => {
                    match s.as_str() {
                        "const" | "__const__" | "__const" => q.konst = true,
                        "volatile" | "__volatile__" | "__volatile" => q.volatile = true,
                        "restrict" | "__restrict__" | "__restrict" => q.restrict = true,
                        _ => {}
                    }
                    self.pos += 1;
                }
                _ => return Ok((q, attrs)),
            }
        }
    }

    /// Parse a declarator.  abstract_ok: allow unnamed (in prototypes /
    /// type names).  Returns the declarator tree.
    pub fn parse_declarator(&mut self, abstract_ok: bool, _in_member: bool) -> Result<Decl, PErr> {
        // (a declarator does not start with attributes: Parser.vy 623)
        if self.at_ident("__attribute__") || self.at_ident("__attribute") || self.at_ident("_Alignas") {
            return Err(self.err("syntax error: attribute before a declarator"));
        }
        let lead = GAttrs::default();
        if self.eat_punct("*") {
            // pointer qualifiers (Elab: `PTR(cv_specs, d)`); their
            // non-type attributes go to the declared name's type
            let (q, mut a) = self.parse_decl_quals()?;
            a.merge(lead);
            let inner = self.parse_declarator(abstract_ok, _in_member)?;
            let d = Decl::Ptr(Box::new(inner), q);
            return Ok(if a == GAttrs::default() { d } else { Decl::Attrs(Box::new(d), a) });
        }
        // in an abstract declarator, `(` followed by `)` or a type starts
        // the parameters of a function type (`int(void)`), not a nested
        // declarator (Parser.vy `direct_abstract_declarator`)
        let fun_suffix = abstract_ok && self.at_punct("(") && {
            self.pos += 1;
            let r = self.at_punct(")") || self.at_type_start();
            self.pos -= 1;
            r
        };
        let mut d: Decl = if !fun_suffix && self.eat_punct("(") {
            // could be parenthesised declarator or grouping: in declarator
            // context '(' starts a nested declarator when followed by
            // '*', '(' or identifier
            // (the name is declared after the whole declarator: `int
            // (*T)(T x)` with a typedef T)
            let saved_dba = std::mem::replace(&mut self.declare_before_attrs, false);
            let nested = self.parse_declarator(abstract_ok, _in_member);
            self.declare_before_attrs = saved_dba;
            let nested = nested?;
            self.expect_punct(")")?;
            Decl::Paren(Box::new(nested))
        } else {
            match self.peek().clone() {
                Tok::Ident(s) if !is_keyword(&s) => {
                    self.pos += 1;
                    Decl::Ident(Some(s))
                }
                _ => Decl::Ident(None),
            }
        };
        // suffixes
        loop {
            if self.eat_punct("[") {
                // `[static q n]`: the qualifiers qualify the array type;
                // Elab rejects a qualified array type anywhere but as
                // the outermost derivation of a parameter
                // (`Cutil.is_qualified_array`; the parameter's array
                // becomes a qualified pointer)
                let mut q = Quals::default();
                let mut qa = GAttrs::default();
                let mut saw_static = false;
                loop {
                    if self.eat_ident("static") {
                        saw_static = true;
                    } else if !(self.at_qualifier() || self.at_ident("__attribute__")) {
                        break;
                    }
                    let (q2, a2) = self.parse_decl_quals()?;
                    q = q.union(q2);
                    qa.merge(a2);
                }
                // Elab.elab_type_declarator (Elab.ml 907-908)
                if saw_static && !self.in_param_decl {
                    return Err(self.err("'static' used in array declarator outside of function prototype"));
                }
                if saw_static && (self.at_punct("]") || !matches!(d, Decl::Ident(_))) {
                    return Err(self.err("'static' used in non-outermost array type derivation"));
                }
                if !q.is_empty() && !self.in_param_decl {
                    return Err(self.err(
                        "type qualifier used in array declarator outside of function prototype",
                    ));
                }
                // (`[*]` is not in CompCert's grammar)
                let size = if self.at_punct("]") {
                    None
                } else {
                    // Elab.elab_type_declarator (Elab.ml 912-926)
                    let v = self.env_dropped(|p| {
                        let raw = p.parse_assignment_expr()?;
                        p.integer_expr(&raw, "size of array is not a compile-time constant")
                    })?;
                    if v.signum() < 0 {
                        return Err(self.err("size of array is negative"));
                    }
                    Some(v)
                };
                self.expect_punct("]")?;
                d = Decl::Array(Box::new(d), size, q);
                if qa != GAttrs::default() {
                    d = Decl::Attrs(Box::new(d), qa);
                }
                continue;
            }
            if self.at_punct("(") {
                // function parameters: only if this is not an abstract
                // parenthesised grouping (handled by caller contexts)
                self.pos += 1;
                // an identifier list (K&R, `PROTO_OLD(d, params)`)
                let is_kr = match self.peek() {
                    Tok::Ident(s) => {
                        !self.is_typedef_name(s)
                            && !self.at_type_start()
                            && !self.at_declaration_start()
                            && matches!(self.peek_at(1), Tok::Punct(",") | Tok::Punct(")"))
                    }
                    _ => false,
                };
                if is_kr {
                    let mut names = Vec::new();
                    loop {
                        names.push(self.ident_name()?);
                        if !self.eat_punct(",") {
                            break;
                        }
                    }
                    self.expect_punct(")")?;
                    self.kr_names = Some(names);
                    d = Decl::Fun(Box::new(d), vec![], true, false);
                    continue;
                }
                // `()`: no prototype (Elab: `TFun(_, None, false, _)`)
                let unproto = self.at_punct(")");
                // (Elab creates one fresh ident per parameter of every
                // function type it elaborates: counted in parse_params)
                let (params, variadic) = self.parse_params()?;
                // `Decl_ident -> Decl_fun ctx` (pre_parser.mly): the
                // parameter list right after the identifier
                if decl_is_ident(&d) {
                    self.ident_proto_tyops = Some(std::mem::take(&mut self.last_params_tyops));
                }
                d = Decl::Fun(Box::new(d), params, unproto, variadic);
                continue;
            }
            break;
        }
        let _ = abstract_ok;
        // init_declarator (pre_parser.mly): a variable's name is declared
        // before its trailing attributes
        if self.declare_before_attrs {
            if let Some(n) = decl_name(&d) {
                self.declare_before_attrs = false;
                self.declare_varname(&n);
            }
        }
        // the declarator's attribute_specifier_list (Parser.vy 623)
        let mut a = self.parse_attrs()?;
        a.merge(lead);
        if a != GAttrs::default() {
            d = Decl::Attrs(Box::new(d), a);
        }
        Ok(d)
    }

    fn parse_params(&mut self) -> Result<(Vec<(Option<String>, Type)>, bool), PErr> {
        // the prototype scope (C11 6.2.1p4): a tag declared in the
        // parameter list is bound there (Elab elaborates the parameters
        // in a new scope)
        let saved_dba = std::mem::replace(&mut self.declare_before_attrs, false);
        self.enter_scope();
        self.enum_consts.push(HashMap::new());
        // the parameters, each visible after its declarator
        // (Elab.elab_parameter's Env.enter_ident)
        self.scopes.push(HashMap::new());
        self.proto_depth += 1;
        let r = self.parse_params_in_scope();
        self.proto_depth -= 1;
        self.scopes.pop();
        // a function definition's body shares this scope (Elab
        // elaborates the body in the parameters' environment): keep the
        // tags and enumerators for `parse_function`
        let sid = self.cur_scope();
        self.last_proto_tags =
            self.tag_bind.iter().filter(|(s, _, _)| *s == sid).map(|(_, t, id)| (t.clone(), *id)).collect();
        self.last_proto_enums = self.enum_consts.pop().unwrap_or_default();
        let m = self.tyctx_marks.last().copied().unwrap_or(0);
        self.last_params_tyops = self.tyctx_ops_since(m);
        self.leave_scope();
        self.declare_before_attrs = saved_dba;
        r
    }

    fn parse_params_in_scope(&mut self) -> Result<(Vec<(Option<String>, Type)>, bool), PErr> {
        let mut params = Vec::new();
        let mut variadic = false;
        if self.eat_punct(")") {
            return Ok((params, false));
        }
        // (void): still one pseudo-parameter for Elab's counting
        if self.at_ident("void") && matches!(self.peek_at(1), Tok::Punct(")")) {
            self.pos += 2;
            self.gensym += 1;
            return Ok((params, false));
        }
        loop {
            // parameter_type_list: `...` follows a parameter (Parser.vy)
            if params.is_empty() && self.at_punct("...") {
                return Err(self.err("syntax error: '...' without a named parameter"));
            }
            if self.eat_punct("...") {
                variadic = true;
                self.expect_punct(")")?;
                break;
            }
            let specs = self.parse_specs()?;
            // Elab.elab_parameter (Elab.ml 984-995)
            if specs.storage == Some(Storage::Typedef) {
                return Err(self.err("'typedef' used in function parameter"));
            }
            if matches!(specs.storage, Some(Storage::Extern | Storage::Static))
                || (specs.storage == Some(Storage::Auto) && !specs.register)
            {
                return Err(self.err("invalid storage class for function parameter"));
            }
            if specs.inline {
                return Err(self.err("'inline' can only appear on functions"));
            }
            if specs.noreturn {
                return Err(self.err("'_Noreturn' can only appear on functions"));
            }
            let base = specs.ty.clone().unwrap_or(t_int32());
            let saved = std::mem::replace(&mut self.in_param_decl, true);
            let decl = self.parse_declarator(true, false);
            self.in_param_decl = saved;
            let decl = decl?;
            let name = decl_name(&decl);
            if let Some(n) = &name {
                self.declare_varname(n);
                if self.enum_consts.last().map_or(false, |m| m.contains_key(n.as_str())) {
                    return Err(self.err(format!("redefinition of parameter '{}'", n)));
                }
            }
            // Elab.elab_parameter (Elab.ml 999-1000)
            if let Some(n) = &name {
                if params.iter().any(|(m, _): &(Option<String>, Type)| m.as_deref() == Some(n.as_str())) {
                    return Err(self.err(format!("redefinition of parameter '{}'", n)));
                }
            }
            let mut ty = self.checked_decl_type(&specs, &decl)?;
            let _ = base;
            if specs.attrs.std_alignas || decl_attrs(&decl).std_alignas {
                return Err(self.err("alignment specified for parameter"));
            }
            if name.is_some() && matches!(ty, Type::Void(_)) {
                return Err(self.err(format!(
                    "argument '{}' may not have 'void' type",
                    name.clone().unwrap_or_default()
                )));
            }
            // Elab.elab_parameter (Elab.ml 1001-1002):
            // Cutil.argument_conversion replaces array and function
            // types by pointer types
            match &ty {
                Type::Array(el, _, at) => {
                    ty = Type::Ptr(el.clone(), Attr { ekind: false, ..at.clone() });
                }
                Type::Fun(..) => {
                    ty = Type::Ptr(Box::new(ty.clone()), Attr::none());
                }
                _ => {}
            }
            if is_qualified_array(&ty) {
                return Err(self.err("type qualifier used in non-outermost array type derivation"));
            }
            // Env.enter_ident of the parameter, after its type
            self.gensym += 1;
            if let Some(n) = &name {
                if let Some(sc) = self.scopes.last_mut() {
                    sc.insert(n.clone(), (n.clone(), ty.clone()));
                }
            }
            params.push((name, ty));
            if self.eat_punct(",") {
                continue;
            }
            self.expect_punct(")")?;
            break;
        }
        // Elab.elab_parameters (Elab.ml 973-978): `f(t)` where `t` is a
        // (qualified, typedef'd) `void` has no parameter; elsewhere an
        // unnamed `void` parameter is an error
        if params.len() == 1 && params[0].0.is_none() && matches!(params[0].1, Type::Void(_)) {
            params.clear();
            return Ok((params, variadic));
        }
        if params.iter().any(|(n, t)| n.is_none() && matches!(t, Type::Void(_))) {
            return Err(self.err("'void' must be the only parameter"));
        }
        Ok((params, variadic))
    }

    /// Parse a type name (for casts / sizeof): specifiers + abstract decl.
    /// `decl_type`, with Elab's checks of `elab_type_declarator`: a
    /// function cannot return an array or a function, and there are no
    /// arrays of functions (through typedefs too).
    fn checked_decl_type(&self, specs: &Specs, d: &Decl) -> Result<Type, PErr> {
        let t = decl_type(specs, d);
        fn check(t: &Type) -> Option<&'static str> {
            match t {
                Type::Fun(args, r, _) => match &**r {
                    Type::Array(..) => Some("function cannot return array type"),
                    Type::Fun(..) => Some("function cannot return function type"),
                    r => check(r).or_else(|| args.iter().find_map(check)),
                },
                Type::Array(el, _, _) => match &**el {
                    Type::Fun(..) => Some("array of functions"),
                    el => check(el),
                },
                Type::Ptr(el, _) => check(el),
                _ => None,
            }
        }
        if let Some(m) = check(&t) {
            return Err(self.err(m));
        }
        // Elab.elab_type_declarator (Elab.ml 901-902): an array's element
        // type is complete
        fn incomplete_elem(p: &Parser, t: &Type) -> bool {
            match t {
                Type::Array(el, _, _) => !p.is_complete(el) || incomplete_elem(p, el),
                Type::Ptr(el, _) => incomplete_elem(p, el),
                Type::Fun(args, r, _) => incomplete_elem(p, r) || args.iter().any(|a| incomplete_elem(p, a)),
                _ => false,
            }
        }
        if incomplete_elem(self, &t) {
            return Err(self.err("array type has incomplete element type"));
        }
        // Cutil.valid_array_size (Elab.ml 923, Cutil.ml 720-729): the
        // array's size in bytes fits in 63 signed bits
        fn sizes_ok(p: &Parser, t: &Type) -> bool {
            match t {
                Type::Array(el, n, _) => {
                    if !sizes_ok(p, el) {
                        return false;
                    }
                    if t.is_unsized_array() || !p.is_complete(el) {
                        return true;
                    }
                    match p.sizeof(el) {
                        Ok(sz) => {
                            let total = BigInt::from_i128(sz).mul(n);
                            total < BigInt::from_i128(1i128 << 62)
                        }
                        Err(_) => true,
                    }
                }
                Type::Ptr(el, _) => sizes_ok(p, el),
                Type::Fun(args, r, _) => sizes_ok(p, r) && args.iter().all(|a| sizes_ok(p, a)),
                _ => true,
            }
        }
        if !sizes_ok(self, &t) {
            return Err(self.err("size of array is too large"));
        }
        // Elab.elab_type_declarator, PTR (Elab.ml 927-930): no
        // restrict-qualified pointer to a function
        fn restrict_ok(d: &Decl, base_is_fun: bool) -> bool {
            match d {
                Decl::Ident(_) => true,
                Decl::Ptr(inner, q) => !(q.restrict && base_is_fun) && restrict_ok(inner, false),
                Decl::Paren(inner) | Decl::Attrs(inner, _) => restrict_ok(inner, base_is_fun),
                Decl::Array(inner, _, _) => restrict_ok(inner, false),
                Decl::Fun(inner, _, _, _) => restrict_ok(inner, true),
            }
        }
        let base_is_fun = matches!(specs.ty, Some(Type::Fun(..)));
        if !restrict_ok(d, base_is_fun) {
            return Err(self.err("pointer to function type may not be 'restrict' qualified"));
        }
        Ok(t)
    }

    pub fn parse_type_name(&mut self) -> Result<Type, PErr> {
        let specs = self.parse_specs()?;
        // type_name: a specifier_qualifier_list and an abstract
        // declarator (Parser.vy)
        if specs.has_storage_or_funspec() {
            return Err(self.err("syntax error: storage class or function specifier in a type name"));
        }
        let base = specs.ty.clone().unwrap_or(t_int32());
        if self.at_punct(",") || self.at_punct(")") || self.at_punct("]") {
            return Ok(add_gattrs_align(&base, &specs.attrs));
        }
        let decl = self.parse_declarator(true, false)?;
        if decl_name(&decl).is_some() {
            return Err(self.err("syntax error: a type name declares no name"));
        }
        self.checked_decl_type(&specs, &decl)
    }
}

// ---------- expression parsing (raw) ----------------------------------

impl Parser {
    pub fn parse_expr(&mut self) -> Result<Raw, PErr> {
        let mut e = self.parse_assignment_expr()?;
        while self.eat_punct(",") {
            let r = self.parse_assignment_expr()?;
            e = Raw::Comma(Box::new(e), Box::new(r));
        }
        Ok(e)
    }

    pub fn parse_assignment_expr(&mut self) -> Result<Raw, PErr> {
        let e = self.parse_conditional()?;
        let ops = [
            "<<=", ">>=", "+=", "-=", "*=", "/=", "%=", "&=", "^=", "|=", "=",
        ];
        for op in ops {
            if self.at_punct(op) {
                self.pos += 1;
                let r = self.parse_assignment_expr()?;
                return Ok(Raw::Assign(
                    if op == "=" { None } else { Some(op.to_string()) },
                    Box::new(e),
                    Box::new(r),
                ));
            }
        }
        Ok(e)
    }

    fn parse_conditional(&mut self) -> Result<Raw, PErr> {
        let e = self.parse_binary(0)?;
        if self.eat_punct("?") {
            let a = self.parse_expr()?;
            self.expect_punct(":")?;
            let b = self.parse_conditional()?;
            return Ok(Raw::Tern(Box::new(e), Box::new(a), Box::new(b)));
        }
        Ok(e)
    }

    fn parse_binary(&mut self, min_prec: i32) -> Result<Raw, PErr> {
        fn prec(op: &str) -> i32 {
            match op {
                "||" => 1,
                "&&" => 2,
                "|" => 3,
                "^" => 4,
                "&" => 5,
                "==" | "!=" => 6,
                "<" | ">" | "<=" | ">=" => 7,
                "<<" | ">>" => 8,
                "+" | "-" => 9,
                "*" | "/" | "%" => 10,
                _ => -1,
            }
        }
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                Tok::Punct(p) => *p,
                _ => break,
            };
            let p = prec(op);
            if p < 0 || p < min_prec {
                break;
            }
            self.pos += 1;
            let rhs = self.parse_binary(p + 1)?;
            lhs = Raw::Bin(op.to_string(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Raw, PErr> {
        if let Tok::Punct(p) = self.peek().clone() {
            match p {
                "++" | "--" | "-" | "+" | "!" | "~" | "*" | "&" => {
                    self.pos += 1;
                    let e = self.parse_unary()?;
                    return Ok(Raw::Unary(p.to_string(), Box::new(e)));
                }
                _ => {}
            }
        }
        if self.at_ident("sizeof") || self.at_ident("__alignof__") || self.at_ident("__alignof")
            || self.at_ident("_Alignof")
        {
            let is_sizeof = self.at_ident("sizeof");
            self.pos += 1;
            if self.eat_punct("(") {
                // type name or parenthesised expression?
                if self.at_type_start() {
                    let ty = self.parse_type_name()?;
                    self.expect_punct(")")?;
                    // `sizeof (type){init}`: of a compound literal
                    if is_sizeof && self.at_punct("{") {
                        let c = self.parse_compound_literal(ty)?;
                        let c = self.parse_postfix_from(c)?;
                        return Ok(Raw::SizeofEx(Box::new(c)));
                    }
                    return Ok(if is_sizeof {
                        Raw::SizeofTy(ty)
                    } else {
                        Raw::AlignofTy(ty)
                    });
                }
                // CompCert's parser accepts `__alignof__`/`_Alignof` of
                // a type name only
                if !is_sizeof {
                    return Err(self.err("syntax error: alignof of an expression"));
                }
                // `sizeof ( expression )` is `sizeof` of a unary
                // expression whose primary is parenthesized: postfix
                // operators apply to it (`sizeof (a)[0]`, `sizeof (f)()`)
                // (Elab keeps only the operand's type, `ESizeof`: what
                // the operand names is not referenced)
                self.no_refs += 1;
                let r = (|| {
                    let e = self.parse_expr()?;
                    self.expect_punct(")")?;
                    let inner = Raw::Unary("paren".into(), Box::new(e));
                    self.parse_postfix_from(inner)
                })();
                self.no_refs -= 1;
                return Ok(Raw::SizeofEx(Box::new(r?)));
            }
            if !is_sizeof {
                return Err(self.err("syntax error: alignof of an expression"));
            }
            self.no_refs += 1;
            let e = self.parse_unary();
            self.no_refs -= 1;
            return Ok(Raw::SizeofEx(Box::new(e?)));
        }
        if self.at_ident("__builtin_va_arg") {
            // handled as a normal call by primary; va_arg's 2nd arg is a
            // type in C, but gcc -E keeps `__builtin_va_arg(ap, int)` --
            // CompCert's parser turns it into sizeof(type).  We special
            // case in primary call parsing below via the callee name.
        }
        self.parse_postfix()
    }

    pub fn type_start_at(&self, n: usize) -> bool {
        match self.peek_at(n) {
            Tok::Ident(s) => {
                matches!(
                    s.as_str(),
                    "void" | "char" | "short" | "int" | "long" | "float" | "double" | "signed"
                        | "unsigned" | "_Bool" | "struct" | "union" | "enum" | "__signed__" | "__signed"
                ) || QUALIFIERS.contains(&s.as_str())
                    || self.is_typedef_name(s)
            }
            Tok::Punct("*") | Tok::Punct("(") => true,
            _ => false,
        }
    }

    pub fn at_type_start(&self) -> bool {
        match self.peek() {
            Tok::Ident(s) => {
                matches!(
                    s.as_str(),
                    "void" | "char" | "short" | "int" | "long" | "float" | "double" | "signed"
                        | "unsigned" | "_Bool" | "struct" | "union" | "enum" | "__signed__" | "__signed"
                        | "_Alignas" | "__attribute__" | "__attribute"
                ) || QUALIFIERS.contains(&s.as_str())
                    || self.is_typedef_name(s)
            }
            // parenthesised contents starting with `*` are always a
            // dereference expression: a cast needs a specifier (or a
            // typedef name) first
            Tok::Punct("*") => false,
            _ => false,
        }
    }

    fn parse_postfix(&mut self) -> Result<Raw, PErr> {
        let e = self.parse_primary()?;
        self.parse_postfix_from(e)
    }

    /// The postfix operators following the primary expression `e`.
    fn parse_postfix_from(&mut self, mut e: Raw) -> Result<Raw, PErr> {
        loop {
            if self.eat_punct("[") {
                let idx = self.parse_expr()?;
                self.expect_punct("]")?;
                e = Raw::Index(Box::new(e), Box::new(idx));
                continue;
            }
            if self.eat_punct(".") {
                let m = self.ident_name()?;
                e = Raw::Member(Box::new(e), m, false);
                continue;
            }
            if self.eat_punct("->") {
                let m = self.ident_name()?;
                e = Raw::Member(Box::new(e), m, true);
                continue;
            }
            if self.at_punct("++") || self.at_punct("--") {
                let op = match self.next_tok() {
                    Tok::Punct(p) => p.to_string(),
                    _ => unreachable!(),
                };
                e = Raw::Post(op, Box::new(e));
                continue;
            }
            if self.at_punct("(") {
                // call; __builtin_va_arg(ap, type) special form
                if let Raw::Ident(ref n, _) = e {
                    if n == "__builtin_va_arg" {
                        self.pos += 1;
                        let ap = self.parse_assignment_expr()?;
                        self.expect_punct(",")?;
                        let ty = self.parse_type_name()?;
                        self.expect_punct(")")?;
                        // encode as call with a sizeof argument marker:
                        // elaborator recognises the callee name.  A
                        // primary expression (Parser.vy): postfix
                        // operators apply to it
                        e = Raw::Call(Box::new(e), vec![ap, Raw::SizeofTy(ty)]);
                        continue;
                    }
                    if n == "__builtin_offsetof" {
                        self.pos += 1;
                        self.no_refs += 1;
                        let r = (|| -> Result<(Type, Raw), PErr> {
                            let ty = self.parse_type_name()?;
                            self.expect_punct(",")?;
                            let desig = self.parse_assignment_expr()?;
                            self.expect_punct(")")?;
                            Ok((ty, desig))
                        })();
                        self.no_refs -= 1;
                        let (ty, desig) = r?;
                        // encode as a call whose first argument is a
                        // sizeof marker, like __builtin_va_arg.
                        e = Raw::Call(Box::new(e), vec![Raw::SizeofTy(ty), desig]);
                        continue;
                    }
                }
                self.pos += 1;
                let (args, refs) = self.capture_refs(|p| {
                    let mut args = Vec::new();
                    if !p.at_punct(")") {
                        loop {
                            args.push(p.parse_assignment_expr()?);
                            if !p.eat_punct(",") {
                                break;
                            }
                        }
                    }
                    Ok(args)
                })?;
                // Elab drops the argument of `__builtin_constant_p`
                // (Elab.ml 1952-1960): it references nothing
                if !crate::is_constant_p_call(&e, &args) {
                    self.replay_refs(refs);
                }
                self.expect_punct(")")?;
                e = Raw::Call(Box::new(e), args);
                continue;
            }
            break;
        }
        Ok(e)
    }

    fn parse_primary(&mut self) -> Result<Raw, PErr> {
        match self.next_tok() {
            Tok::Ident(s) if s == "_Generic" => self.parse_generic(),
            // a typedef name is a TYPEDEF_NAME token, not an expression
            Tok::Ident(s) if self.is_typedef_name(&s) => {
                Err(self.err(format!("syntax error before '{}'", s)))
            }
            // keywords of their own syntax (BUILTIN_VA_ARG, BUILTIN_OFFSETOF)
            Tok::Ident(s)
                if (s == "__builtin_va_arg" || s == "__builtin_offsetof") && !self.at_punct("(") =>
            {
                Err(self.err(format!("syntax error after '{}'", s)))
            }
            Tok::Ident(s)
                if !is_keyword(&s) || s == "__builtin_va_arg" || s == "__builtin_offsetof" =>
            {
                Ok(Raw::Ident(s, (self.pos - 1) as u32))
            }
            Tok::Ident(s) => Err(self.err(format!("syntax error before '{}'", s))),
            Tok::Int(v, suf) => Ok(Raw::Int(v, suf)),
            Tok::Float(v, kind) => Ok(Raw::Float(v, kind)),
            Tok::Char(v, k) => Ok(Raw::Char(v, k)),
            Tok::Str(bytes) => {
                // string concatenation
                let mut b = bytes;
                while let Tok::Str(more) = self.peek().clone() {
                    self.pos += 1;
                    b.extend_from_slice(&more);
                }
                Ok(Raw::Str(b))
            }
            Tok::WideStr(codes, k) => Ok(Raw::WideStr(codes, k)),
            Tok::BadStr(m) => Ok(Raw::BadStr(m)),
            Tok::Punct("(") => {
                if self.at_type_start() {
                    // cast
                    let ty = self.parse_type_name()?;
                    self.expect_punct(")")?;
                    // compound literal (type){...} (a postfix expression)
                    if self.at_punct("{") {
                        return self.parse_compound_literal(ty);
                    }
                    let e = self.parse_unary()?;
                    Ok(Raw::Cast(ty, Box::new(e)))
                } else {
                    let e = self.parse_expr()?;
                    self.expect_punct(")")?;
                    Ok(Raw::Unary("paren".into(), Box::new(e)))
                }
            }
            t => Err(self.err(format!("expected expression, got {:?}", t))),
        }
    }

    /// A generic selection (Parser.vy `generic_selection`, Elab.ml
    /// 1831-1855): the selector and every association are elaborated
    /// (typing only, as for a `sizeof` operand: what they reference is
    /// not kept), the association types checked
    /// (`elab_generic_association`, Elab.ml 2542-2568), and the
    /// expression of the association whose type is compatible
    /// (`AttrCompat`) with the selector's type after pointer decay and
    /// erasure of its top-level attributes, else of `default`, is the
    /// result.
    fn parse_generic(&mut self) -> Result<Raw, PErr> {
        self.expect_punct("(")?;
        // Elab keeps only the selected expression: what the controlling
        // expression, the type names and the other associations
        // reference is not referenced (Cleanup)
        let (sel, _) = self.capture_refs(|p| p.parse_assignment_expr())?;
        let mut assocs: Vec<(Option<Type>, Raw)> = Vec::new();
        let mut assoc_refs: Vec<Vec<usize>> = Vec::new();
        loop {
            self.expect_punct(",")?;
            let ty = if self.eat_ident("default") {
                None
            } else {
                Some(self.capture_refs(|p| p.parse_type_name())?.0)
            };
            self.expect_punct(":")?;
            let (e, refs) = self.capture_refs(|p| p.parse_assignment_expr())?;
            assocs.push((ty, e));
            assoc_refs.push(refs);
            if self.at_punct(")") {
                break;
            }
        }
        self.expect_punct(")")?;
        self.sizeof_depth += 1;
        let r = self.capture_refs(|p| p.generic_select(&sel, &assocs));
        self.sizeof_depth -= 1;
        let (k, _) = r?;
        self.replay_refs(assoc_refs.swap_remove(k));
        Ok(assocs.swap_remove(k).1)
    }

    fn generic_select(&mut self, sel: &Raw, assocs: &[(Option<Type>, Raw)]) -> Result<usize, PErr> {
        let st = self.typeof_raw(sel)?;
        for (i, (oty, e)) in assocs.iter().enumerate() {
            match oty {
                None => {
                    if assocs[..i].iter().any(|(t, _)| t.is_none()) {
                        return Err(self.err("duplicate default generic association"));
                    }
                }
                Some(t) => {
                    if matches!(t, Type::Fun(..)) {
                        return Err(self.err("function type in generic association"));
                    }
                    if !self.is_complete(t) {
                        return Err(self.err("incomplete type in generic association"));
                    }
                    if assocs[..i].iter().any(|(t2, _)| t2.as_ref().is_some_and(|t2| generic_compatible(t, t2))) {
                        return Err(self.err(
                            "type in generic association compatible with previously specified type",
                        ));
                    }
                }
            }
            self.typeof_raw(e)?;
        }
        // pointer_decay, then erase_attributes_type
        let st = match st {
            Type::Array(el, _, _) => Type::Ptr(el, Attr::none()),
            t @ Type::Fun(..) => Type::Ptr(Box::new(t), Attr::none()),
            t => {
                let k = t.attr().kind_only();
                t.with_attr(k)
            }
        };
        let exact: Vec<usize> = (0..assocs.len())
            .filter(|&i| assocs[i].0.as_ref().is_some_and(|t| generic_compatible(&st, t)))
            .collect();
        match exact.as_slice() {
            [k] => Ok(*k),
            [_, _, ..] => Err(self.err("'_Generic' selector is compatible with several associations")),
            [] => match assocs.iter().position(|(t, _)| t.is_none()) {
                Some(k) => Ok(k),
                None => Err(self.err("'_Generic' selector is not compatible with any association")),
            },
        }
    }
}

/// `Cutil.compatible_types AttrCompat`: `elab_compatible`, and the same
/// standard qualifiers at every level.
fn generic_compatible(t1: &Type, t2: &Type) -> bool {
    // (the qualifiers of `void` and of a function's result count;
    // those at the top of a parameter do not: AttrIgnoreTop)
    fn quals(t1: &Type, t2: &Type) -> bool {
        let (a1, a2) = (t1.attr(), t2.attr());
        a1.konst == a2.konst
            && a1.volatile == a2.volatile
            && match (t1, t2) {
                (Type::Ptr(e1, _), Type::Ptr(e2, _)) | (Type::Array(e1, _, _), Type::Array(e2, _, _)) => {
                    quals(e1, e2)
                }
                (Type::Void(v1), Type::Void(v2)) => v1.konst == v2.konst && v1.volatile == v2.volatile,
                (Type::Fun(p1, r1, _), Type::Fun(p2, r2, _)) => {
                    quals(r1, r2)
                        && p1.iter().zip(p2.iter()).all(|(x, y)| quals(&x.remove_quals(), &y.remove_quals()))
                }
                _ => true,
            }
    }
    elab_compatible(t1, t2) && quals(t1, t2)
}

// ---------- constant evaluation (Ceval / CInitData constants) ----------

#[derive(Clone, Debug)]
pub enum Const {
    Int(BigInt),
    Float(f64),
    Single(f32),
    Addr(String, BigInt),
    Null,
}

impl Const {
    pub fn as_int(&self) -> Option<BigInt> {
        match self {
            Const::Int(v) => Some(v.clone()),
            Const::Null => Some(BigInt::zero()),
            _ => None,
        }
    }
}

pub fn wrap_int(v: &BigInt, ty: &Type) -> BigInt {
    // wrap to the width/signedness of an integer type (two's complement)
    let bits: u32 = match ty {
        Type::Int(IntSize::IBool, _, _) => 1,
        Type::Int(IntSize::I8, _, _) => 8,
        Type::Int(IntSize::I16, _, _) => 16,
        Type::Int(IntSize::I32, _, _) => 32,
        Type::Long(..) => 64,
        Type::Ptr(..) => 64,
        _ => return v.clone(),
    };
    let modulus = BigInt::one().shl(bits);
    let (_, mut r) = v.divmod_trunc(&modulus);
    if r.signum() < 0 {
        r = r.add(&modulus);
    }
    let signed = matches!(
        ty,
        Type::Int(_, Sign::Signed, _) | Type::Long(Sign::Signed, _)
    );
    if signed {
        let sign_bit = BigInt::one().shl(bits - 1);
        if r.cmp(&sign_bit) != std::cmp::Ordering::Less {
            r = r.sub(&modulus);
        }
    }
    r
}

/// The type of an integer constant: the first of Elab's candidate
/// kinds that represents it (`elab_int_constant`; the lexer rejected
/// the literals none represents).
pub fn int_const_type(v: &BigInt, suf: &IntSuffix, hex: bool) -> Type {
    let suf = IntSuffix { hex, ..suf.clone() };
    match crate::lexer::int_kind(v, &suf).unwrap_or(0) {
        0 => t_int32(),
        1 => t_uint(),
        2 => Type::Long(Sign::Signed, Attr::none()),
        3 => Type::Long(Sign::Unsigned, Attr::none()),
        // Elab's ILongLong / IULongLong (`Attr::ekind`)
        4 => Type::Long(Sign::Signed, Attr::none()).with_kind(),
        _ => Type::Long(Sign::Unsigned, Attr::none()).with_kind(),
    }
}

impl Parser {
    pub fn eval_const(&mut self, r: &Raw) -> Result<Const, PErr> {
        match r {
            Raw::Int(v, suf) => {
                let ty = int_const_type(v, suf, suf.hex);
                Ok(Const::Int(wrap_int(v, &ty)))
            }
            Raw::Char(v, _) => Ok(Const::Int(v.clone())),
            Raw::Float(f, kind) => {
                if *kind == FloatKind::LongDouble && !self.opts.flongdouble {
                    return Err(self.err("unsupported feature: 'long double' floating-point constant"));
                }
                if *kind == FloatKind::Single {
                    Ok(Const::Single(*f as f32))
                } else {
                    Ok(Const::Float(*f))
                }
            }
            Raw::Ident(name, ident_pos) => { self.lookup_pos.set(*ident_pos);
                if let Some(v) = self.enum_val(name) {
                    if let Some(cid) = self.enum_id_of(name) {
                        self.mark_ref(cid);
                    }
                    return Ok(Const::Int(v));
                }
                if let Some(ty) = self.lookup_var(name) {
                    if matches!(ty, Type::Array(..) | Type::Fun(..)) {
                        let actual = self.lookup_actual_name(name);
                        return Ok(Const::Addr(actual, BigInt::zero()));
                    }
                    Err(self.err(format!("`{}` is not a constant", name)))
                } else {
                    Err(self.err(format!("undeclared identifier `{}`", name)))
                }
            }
            Raw::Str(bytes) => {
                let n = self.string_literal(bytes);
                Ok(Const::Addr(n, BigInt::zero()))
            }
            Raw::WideStr(codes, k) => {
                let n = self.wide_string_literal(codes, *k);
                Ok(Const::Addr(n, BigInt::zero()))
            }
            // a compound literal of a global initializer is a static
            // variable (Unblock): its address if it decays
            Raw::Compound(ty, _, uid) => match self.cl_globals.get(uid) {
                Some((n, _)) if matches!(ty, Type::Array(..)) => Ok(Const::Addr(n.clone(), BigInt::zero())),
                _ => Err(self.err("not a compile-time constant")),
            },
            Raw::Unary(op, e) => match op.as_str() {
                "paren" => self.eval_const(e),
                "-" => {
                    let c = self.eval_const(e)?;
                    match c {
                        Const::Int(v) => Ok(Const::Int(v.negated())),
                        Const::Float(f) => Ok(Const::Float(-f)),
                        Const::Single(f) => Ok(Const::Single(-f)),
                        _ => Err(self.err("undefined unary operation")),
                    }
                }
                "+" => self.eval_const(e),
                "!" => {
                    let c = self.eval_const(e)?;
                    match c {
                        Const::Int(v) => Ok(Const::Int(BigInt::from_i128(if v.is_zero() {
                            1
                        } else {
                            0
                        }))),
                        _ => Err(self.err("undefined unary operation")),
                    }
                }
                "~" => {
                    let c = self.eval_const(e)?;
                    match c {
                        Const::Int(v) => Ok(Const::Int(v.negated().sub(&BigInt::one()))),
                        _ => Err(self.err("undefined unary operation")),
                    }
                }
                "*" => {
                    // dereference of an address constant: the lvalue it
                    // denotes, used through decay (arrays/functions) or
                    // through `&` -- return the address itself.
                    match self.eval_const(e)? {
                        Const::Addr(n, o) => Ok(Const::Addr(n, o)),
                        Const::Null => Ok(Const::Addr(String::new(), BigInt::zero())),
                        Const::Int(v) => Ok(Const::Addr(String::new(), v)),
                        _ => Err(self.err("undefined unary operation")),
                    }
                }
                "&" => self.eval_address(e),
                _ => Err(self.err("undefined unary operation")),
            },
            Raw::Bin(op, a, b) => {
                // CInitData evaluates *every* operand of `&&`/`||`
                // (the unselected one too), but converts only the
                // selected one to _Bool (journal R2 / review S1(b)).
                match op.as_str() {
                    "&&" => {
                        let x = self.eval_const(a)?;
                        let y = self.eval_const(b)?;
                        let lhs = bool_val(&x)
                            .ok_or_else(|| self.err("undefined && operation"))?;
                        if !lhs {
                            return Ok(Const::Int(BigInt::zero()));
                        }
                        let rhs = bool_val(&y)
                            .ok_or_else(|| self.err("undefined cast"))?;
                        return Ok(Const::Int(BigInt::from_i128(if rhs { 1 } else { 0 })));
                    }
                    "||" => {
                        let x = self.eval_const(a)?;
                        let y = self.eval_const(b)?;
                        let lhs = bool_val(&x)
                            .ok_or_else(|| self.err("undefined || operation"))?;
                        if lhs {
                            return Ok(Const::Int(BigInt::one()));
                        }
                        let rhs = bool_val(&y)
                            .ok_or_else(|| self.err("undefined cast"))?;
                        return Ok(Const::Int(BigInt::from_i128(if rhs { 1 } else { 0 })));
                    }
                    _ => {}
                }
                let x = self.eval_const(a)?;
                let y = self.eval_const(b)?;
                // address arithmetic (values are byte offsets; the scale
                // comes from the pointer operand's type)
                if matches!(x, Const::Addr(..) | Const::Null)
                    || matches!(y, Const::Addr(..) | Const::Null)
                {
                    return self.eval_addr_bin(op, a, x, b, y);
                }
                match (x, y) {
                    (Const::Int(x), Const::Int(y)) => {
                        let v = match op.as_str() {
                            "+" => x.add(&y),
                            "-" => x.sub(&y),
                            "*" => x.mul(&y),
                            "/" => {
                                if y.is_zero() {
                                    return Err(self.err("undefined binary operation"));
                                }
                                x.divmod_trunc(&y).0
                            }
                            "%" => {
                                if y.is_zero() {
                                    return Err(self.err("undefined binary operation"));
                                }
                                x.divmod_trunc(&y).1
                            }
                            "<<" => x.shl(y.to_u64().unwrap_or(0) as u32),
                            ">>" => {
                                // arithmetic shift via trunc division by 2^n
                                let n = y.to_u64().unwrap_or(0) as u32;
                                let d = BigInt::one().shl(n);
                                let (q, r) = x.divmod_trunc(&d);
                                if x.signum() < 0 && !r.is_zero() {
                                    q.sub(&BigInt::one())
                                } else {
                                    q
                                }
                            }
                            "&" => bitwise(&x, &y, |a, b| a & b),
                            "|" => bitwise(&x, &y, |a, b| a | b),
                            "^" => bitwise(&x, &y, |a, b| a ^ b),
                            "==" => bi(x == y),
                            "!=" => bi(x != y),
                            "<" => bi(x.cmp(&y) == std::cmp::Ordering::Less),
                            ">" => bi(x.cmp(&y) == std::cmp::Ordering::Greater),
                            "<=" => bi(x.cmp(&y) != std::cmp::Ordering::Greater),
                            ">=" => bi(x.cmp(&y) != std::cmp::Ordering::Less),
                            _ => return Err(self.err("bad constant operator")),
                        };
                        Ok(Const::Int(v))
                    }
                    (Const::Float(x), Const::Float(y)) => {
                        let v = match op.as_str() {
                            "+" => x + y,
                            "-" => x - y,
                            "*" => x * y,
                            "/" => x / y,
                            _ => return Err(self.err("bad float constant operator")),
                        };
                        Ok(Const::Float(v))
                    }
                    (Const::Single(x), Const::Single(y)) => {
                        let v = match op.as_str() {
                            "+" => x + y,
                            "-" => x - y,
                            "*" => x * y,
                            "/" => x / y,
                            _ => return Err(self.err("bad float constant operator")),
                        };
                        Ok(Const::Single(v))
                    }
                    (Const::Single(x), Const::Float(y)) => float_bin(op, x as f64, y),
                    (Const::Float(x), Const::Single(y)) => float_bin(op, x, y as f64),
                    (Const::Single(x), Const::Int(y)) => {
                        let y = y.to_i128().unwrap_or(0) as f32;
                        match op.as_str() {
                            "+" => Ok(Const::Single(x + y)),
                            "-" => Ok(Const::Single(x - y)),
                            "*" => Ok(Const::Single(x * y)),
                            "/" => Ok(Const::Single(x / y)),
                            _ => Err(self.err("bad float constant operator")),
                        }
                    }
                    (Const::Int(x), Const::Single(y)) => {
                        let x = x.to_i128().unwrap_or(0) as f32;
                        match op.as_str() {
                            "+" => Ok(Const::Single(x + y)),
                            "-" => Ok(Const::Single(x - y)),
                            "*" => Ok(Const::Single(x * y)),
                            "/" => Ok(Const::Single(x / y)),
                            _ => Err(self.err("bad float constant operator")),
                        }
                    }
                    (Const::Float(x), Const::Int(y)) => {
                        let y = y.to_i128().unwrap_or(0) as f64;
                        float_bin(op, x, y)
                    }
                    (Const::Int(x), Const::Float(y)) => {
                        let x = x.to_i128().unwrap_or(0) as f64;
                        float_bin(op, x, y)
                    }
                    _ => Err(self.err("undefined binary operation")),
                }
            }
            Raw::Tern(c, a, b) => {
                // CInitData evaluates *both* branches (an undefined
                // operation in the unselected branch is an error), then
                // selects by the condition (journal R2).
                let cv = self.eval_const(c)?;
                let cond =
                    bool_val(&cv).ok_or_else(|| self.err("condition is undefined"))?;
                let av = self.eval_const(a);
                let bv = self.eval_const(b);
                if cond {
                    bv?;
                    av
                } else {
                    av?;
                    bv
                }
            }
            Raw::SizeofTy(ty) => {
                self.check_sizeof_type(ty)?;
                Ok(Const::Int(BigInt::from_i128(self.sizeof(ty)?)))
            }
            Raw::SizeofEx(e) => {
                self.sizeof_depth += 1;
                let ty = self.typeof_raw(e);
                let bf = if ty.is_ok() { self.check_sizeof_bitfield(e) } else { Ok(()) };
                self.sizeof_depth -= 1;
                let ty = ty?;
                bf?;
                self.check_sizeof_type(&ty)?;
                Ok(Const::Int(BigInt::from_i128(self.sizeof(&ty)?)))
            }
            Raw::AlignofTy(ty) => {
                self.check_alignof_type(ty)?;
                Ok(Const::Int(BigInt::from_i128(self.alignof(ty)?)))
            }
            Raw::Cast(ty, e) => {
                let c = self.eval_const(e)?;
                cast_const(self, ty, c)
            }
            Raw::Index(a, i) => {
                // address of an element (the value itself is a load and
                // is not a scalar constant; its address is)
                let base = match self.eval_const(a)? {
                    Const::Addr(n, o) => (n, o),
                    Const::Null => (String::new(), BigInt::zero()),
                    _ => return Err(self.err("undefined binary operation")),
                };
                let idx = self
                    .eval_const(i)?
                    .as_int()
                    .ok_or_else(|| self.err("undefined binary operation"))?;
                let el = self.ptr_elem_size(a, !base.0.is_empty())?;
                Ok(Const::Addr(base.0, base.1.add(&idx.mul(&BigInt::from_i128(el)))))
            }
            Raw::Member(e, m, arrow) => {
                let base_raw: &Raw = e;
                let base_ty = self.typeof_ctyping(base_raw)?;
                let sty = if *arrow {
                    match base_ty {
                        Type::Ptr(el, _) => *el,
                        Type::Array(el, _, _) => *el,
                        _ => return Err(self.err("undefined binary operation")),
                    }
                } else {
                    base_ty
                };
                if let Some(r2) = self.anon_member_access(&sty, e, m, *arrow) {
                    return self.eval_const(&r2);
                }
                let tag = match &sty {
                    Type::Struct(id, _) | Type::Union(id, _) => id.clone(),
                    _ => return Err(self.err("undefined binary operation")),
                };
                let info = self
                    .composites
                    .get(&tag)
                    .cloned()
                    .ok_or_else(|| self.err("undefined binary operation"))?;
                let ofs = info
                    .member(m)
                    .map(|(_, o, _)| *o)
                    .ok_or_else(|| self.err("undefined binary operation"))?;
                // base as an address
                let base = if *arrow {
                    match self.eval_const(base_raw)? {
                        Const::Addr(n, o) => (n, o),
                        Const::Null => (String::new(), BigInt::zero()),
                        Const::Int(v) => (String::new(), v),
                        _ => return Err(self.err("undefined binary operation")),
                    }
                } else {
                    match &**e {
                        Raw::Ident(name, ident_pos) => { self.lookup_pos.set(*ident_pos);
                            (self.lookup_actual_name(name), BigInt::zero())
                        }
                        Raw::Compound(..) => match self.eval_address(base_raw)? {
                            Const::Addr(n, o) => (n, o),
                            _ => return Err(self.err("undefined binary operation")),
                        },
                        _ => match self.eval_const(base_raw)? {
                            Const::Addr(n, o) => (n, o),
                            _ => return Err(self.err("undefined binary operation")),
                        },
                    }
                };
                Ok(Const::Addr(base.0, base.1.add(&BigInt::from_i128(ofs))))
            }
            Raw::Call(f, args) => {
                if let (Raw::Ident(n, _), [Raw::SizeofTy(ty), desig]) =
                    (&**f, args.as_slice())
                {
                    if n == "__builtin_offsetof" {
                        let ty = ty.clone();
                        return Ok(Const::Int(self.offsetof_of(&ty, desig)?));
                    }
                }
                Err(self.err("not a constant expression"))
            }
            _ => Err(self.err("not a constant expression")),
        }
    }

    /// The address denoted by an lvalue constant expression.
    pub fn eval_address(&mut self, e: &Raw) -> Result<Const, PErr> {
        match e {
            Raw::Ident(name, ident_pos) => { self.lookup_pos.set(*ident_pos);
                let actual = self.lookup_actual_name(name);
                Ok(Const::Addr(actual, BigInt::zero()))
            }
            Raw::Unary(op, inner) if op == "paren" => self.eval_address(inner),
            Raw::Compound(_, _, uid) => match self.cl_globals.get(uid) {
                Some((n, _)) => Ok(Const::Addr(n.clone(), BigInt::zero())),
                None => Err(self.err("not a compile-time constant")),
            },
            Raw::Unary(op, inner) if op == "*" => self.eval_const(inner),
            Raw::Index(..) | Raw::Member(..) => self.eval_const(e),
            Raw::Str(_) => self.eval_const(e),
            _ => match self.eval_const(e)? {
                c @ Const::Addr(..) => Ok(c),
                Const::Null => Ok(Const::Addr(String::new(), BigInt::zero())),
                _ => Err(self.err("undefined unary operation")),
            },
        }
    }

    /// The scale of address arithmetic over the base `a` of a constant
    /// initializer: `Ctypes.sizeof` of the pointed-to type of the
    /// Ctyping type of `a` (C2C evaluates initializers over the
    /// Ctyping-typed expression; `sizeof Tvoid = 1`, also for a function
    /// designator).  A base that is not a pointer is rejected:
    /// `Ctyping.type_binop` fails on `void` (`*(1 ? &a3 : 0) + 1`, where
    /// `1 ? &a3 : 0` is `void *`), and CInitData cannot add to a
    /// symbolic address cast to an integer type (`(long)a3 + 1`; an
    /// absolute one is an integer: `(long)(char *)0 + 5`).
    fn ptr_elem_size(&mut self, a: &Raw, symbolic: bool) -> Result<i128, PErr> {
        let t = self.typeof_ctyping(a)?;
        let el = match t {
            Type::Ptr(el, _) | Type::Array(el, _, _) => *el,
            Type::Fun(..) => return Ok(1),
            Type::Int(..) | Type::Long(..) if !symbolic => return Ok(1),
            _ => return Err(self.err("undefined binary operation (address arithmetic over a non-pointer)")),
        };
        match el {
            Type::Void(_) | Type::Fun(..) => Ok(1),
            el => self.sizeof(&el),
        }
    }

    /// Elab's `check_ptr_arith` on the base `a` of `+` / `-` in a
    /// constant initializer: Elab's type of `a` (Elab typing mode).
    fn check_ptr_arith_const(&mut self, a: &Raw) -> Result<(), PErr> {
        let t = self.typeof_elab(a, |p, r| p.typeof_noeval(r))?;
        let t = typeconv(&t);
        let saved = std::mem::replace(&mut self.elab_typing, true);
        let r = self.check_ptr_arith(&t, a);
        self.elab_typing = saved;
        r
    }

    fn eval_addr_bin(
        &mut self,
        op: &str,
        a_raw: &Raw,
        x: Const,
        b_raw: &Raw,
        y: Const,
    ) -> Result<Const, PErr> {
        let to_addr = |c: Const| -> Option<(String, BigInt)> {
            match c {
                Const::Addr(n, o) => Some((n, o)),
                Const::Null => Some((String::new(), BigInt::zero())),
                _ => None,
            }
        };
        // comparisons of integer (absolute) addresses are integer
        // comparisons; of symbolic pointers, undefined
        if matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=") {
            let abs = |c: &Const| -> Option<BigInt> {
                match c {
                    Const::Addr(n, o) if n.is_empty() => Some(o.clone()),
                    Const::Null => Some(BigInt::zero()),
                    Const::Int(v) => Some(v.clone()),
                    _ => None,
                }
            };
            if let (Some(u), Some(v)) = (abs(&x), abs(&y)) {
                let ord = u.cmp(&v);
                return Ok(Const::Int(bi(match op {
                    "==" => ord == std::cmp::Ordering::Equal,
                    "!=" => ord != std::cmp::Ordering::Equal,
                    "<" => ord == std::cmp::Ordering::Less,
                    ">" => ord == std::cmp::Ordering::Greater,
                    "<=" => ord != std::cmp::Ordering::Greater,
                    _ => ord != std::cmp::Ordering::Less,
                })));
            }
            return Err(self.err("undefined binary operation"));
        }
        match op {
            "+" | "-" => {
                if let (Some((n, o)), Const::Int(d)) = (to_addr(x.clone()), y.clone()) {
                    let scale = self.ptr_elem_size(a_raw, !n.is_empty())?;
                    self.check_ptr_arith_const(a_raw)?;
                    let d = d.mul(&BigInt::from_i128(scale));
                    let o = if op == "+" { o.add(&d) } else { o.sub(&d) };
                    return Ok(Const::Addr(n, o));
                }
                if let (Const::Int(d), Some((n, o))) = (x.clone(), to_addr(y.clone())) {
                    if op == "+" {
                        let scale = self.ptr_elem_size(b_raw, !n.is_empty())?;
                        self.check_ptr_arith_const(b_raw)?;
                        let d = d.mul(&BigInt::from_i128(scale));
                        return Ok(Const::Addr(n, o.add(&d)));
                    }
                    return Err(self.err("undefined binary operation"));
                }
                if let (Some((n1, o1)), Some((n2, o2))) = (to_addr(x), to_addr(y)) {
                    if op == "-" && n1 == n2 {
                        let scale = self.ptr_elem_size(a_raw, !n1.is_empty())?.max(1);
                        self.check_ptr_arith_const(a_raw)?;
                        self.check_ptr_arith_const(b_raw)?;
                        let diff = o1.sub(&o2);
                        let (q, _r) = diff.divmod_trunc(&BigInt::from_i128(scale));
                        return Ok(Const::Int(q));
                    }
                    return Err(self.err("undefined binary operation"));
                }
                Err(self.err("undefined binary operation"))
            }
            _ => Err(self.err("undefined binary operation")),
        }
    }

    /// Type of the operand of `sizeof` in a constant expression (Elab's
    /// typing, `typeof_elab`).
    pub fn typeof_raw(&mut self, r: &Raw) -> Result<Type, PErr> {
        self.typeof_elab(r, |p, r| Ok(p.elab_rvalue(r)?.ty()))
    }

    /// Run `f` in Elab typing mode (`elab_typing`): only where C2C reads
    /// Elab's `etyp`, i.e. the operand of `sizeof` (expressions and
    /// constant expressions) and the argument types of the `printf` and
    /// annotation builtins (`etyp`).  Everything else, constant
    /// initializers included (C2C evaluates them over the Ctyping-typed
    /// expression), stays in Ctyping mode (`typeof_ctyping`).
    pub fn typeof_elab(
        &mut self,
        r: &Raw,
        f: impl FnOnce(&mut Self, &Raw) -> Result<Type, PErr>,
    ) -> Result<Type, PErr> {
        let saved = std::mem::replace(&mut self.elab_typing, true);
        let t = f(self, r);
        self.elab_typing = saved;
        t
    }

    /// `typeof_noeval` in Ctyping mode, for the address arithmetic of
    /// constant initializers.
    fn typeof_ctyping(&mut self, r: &Raw) -> Result<Type, PErr> {
        let saved = std::mem::replace(&mut self.elab_typing, false);
        let t = self.typeof_noeval(r);
        self.elab_typing = saved;
        t
    }
}

fn bi(b: bool) -> BigInt {
    BigInt::from_i128(if b { 1 } else { 0 })
}

/// Cop.bool_val against the empty memory: a symbolic pointer has no
/// truth value; an integer (absolute) address does.
pub fn bool_val(c: &Const) -> Option<bool> {
    match c {
        Const::Int(v) => Some(!v.is_zero()),
        Const::Float(f) => Some(*f != 0.0),
        Const::Single(f) => Some(*f != 0.0),
        Const::Null => Some(false),
        Const::Addr(n, o) => {
            if n.is_empty() {
                Some(!o.is_zero())
            } else {
                None
            }
        }
    }
}

pub fn const_truthy(c: &Const) -> bool {
    match c {
        Const::Int(v) => !v.is_zero(),
        Const::Float(f) => *f != 0.0,
        Const::Single(f) => *f != 0.0,
        Const::Null => false,
        Const::Addr(n, o) => !n.is_empty() || !o.is_zero(),
    }
}

fn float_bin(op: &str, x: f64, y: f64) -> Result<Const, PErr> {
    let v = match op {
        "+" => Const::Float(x + y),
        "-" => Const::Float(x - y),
        "*" => Const::Float(x * y),
        "/" => Const::Float(x / y),
        "==" => return Ok(Const::Int(bi(x == y))),
        "!=" => return Ok(Const::Int(bi(x != y))),
        "<" => return Ok(Const::Int(bi(x < y))),
        ">" => return Ok(Const::Int(bi(x > y))),
        "<=" => return Ok(Const::Int(bi(x <= y))),
        ">=" => return Ok(Const::Int(bi(x >= y))),
        _ => {
            return Err(PErr {
                msg: "undefined binary operation".into(),
                line: 0,
                file: String::new(),
            })
        }
    };
    Ok(v)
}

/// Casts of constants (Ceval/CInitData): float->integer is undefined when
/// the value does not fit, address->integer is undefined, integer->pointer
/// gives an absolute address.
pub fn cast_const(p: &Parser, ty: &Type, c: Const) -> Result<Const, PErr> {
    let err = |m: &str| PErr { msg: m.into(), line: 0, file: String::new() };
    let c = match c {
        Const::Single(f) => Const::Float(f as f64),
        other => other,
    };
    match c {
        Const::Single(_) => unreachable!(),
        Const::Int(v) => {
            if is_float_ty(ty) {
                let f = bigint_to_f64(&v);
                Ok(if matches!(ty, Type::Float(FloatSize::F32, _)) {
                    Const::Single(f as f32)
                } else {
                    Const::Float(f)
                })
            } else if matches!(ty, Type::Ptr(..)) {
                Ok(Const::Addr(String::new(), v))
            } else if matches!(ty, Type::Void(_)) {
                Ok(Const::Int(BigInt::zero()))
            } else {
                Ok(Const::Int(wrap_int(&v, ty)))
            }
        }
        Const::Float(f) => {
            if is_integer(ty) {
                if !float_fits(f, ty) {
                    return Err(err("undefined cast"));
                }
                Ok(Const::Int(wrap_int(
                    &BigInt::from_i128(f as i128),
                    ty,
                )))
            } else if is_ptr(ty) {
                Err(err("undefined cast"))
            } else if matches!(ty, Type::Float(FloatSize::F32, _)) {
                Ok(Const::Single(f as f32))
            } else {
                Ok(Const::Float(f))
            }
        }
        Const::Null => {
            if is_integer(ty) {
                Ok(Const::Int(BigInt::zero()))
            } else if is_ptr(ty) {
                Ok(Const::Null)
            } else if is_float_ty(ty) {
                Err(err("undefined cast"))
            } else {
                Ok(Const::Null)
            }
        }
        Const::Addr(n, o) => {
            if is_ptr(ty) || matches!(ty, Type::Fun(..)) {
                Ok(Const::Addr(n, o))
            } else if matches!(ty, Type::Void(_)) {
                Ok(Const::Int(BigInt::zero()))
            } else if matches!(ty, Type::Int(IntSize::IBool, _, _)) {
                if n.is_empty() {
                    Ok(Const::Int(BigInt::from_i128(if o.is_zero() { 0 } else { 1 })))
                } else {
                    Err(err("undefined cast"))
                }
            } else if is_integer(ty) {
                // a pointer cast to an integer type stays a pointer
                // value in Cop: it only becomes a number when stored
                // into a 64-bit integer (see const_to_init)
                Ok(Const::Addr(n, o))
            } else if n.is_empty() {
                Ok(Const::Int(wrap_int(&o, ty)))
            } else {
                let _ = p;
                Err(err("undefined cast"))
            }
        }
    }
}

/// Cop's float->integer cast definedness: the conversion is done at
/// 32-bit (or 64-bit for long) precision, then truncated to the chunk.
pub fn float_fits(f: f64, ty: &Type) -> bool {
    if !f.is_finite() {
        return false;
    }
    match ty {
        Type::Int(IntSize::IBool, _, _) => true,
        Type::Int(_, Sign::Unsigned, _) => f >= 0.0 && f < 4294967296.0,
        Type::Int(_, Sign::Signed, _) => f >= -2147483648.0 && f < 2147483648.0,
        Type::Long(Sign::Unsigned, _) => f >= 0.0 && f < 18446744073709551616.0,
        Type::Long(Sign::Signed, _) => f >= -9223372036854775808.0 && f < 9223372036854775808.0,
        Type::Ptr(..) => false,
        _ => true,
    }
}

pub fn float_to_init(f: f64, ty: &Type) -> Result<InitData, PErr> {
    let err = PErr { msg: "undefined cast".into(), line: 0, file: String::new() };
    if matches!(ty, Type::Float(FloatSize::F64, _)) {
        return Ok(InitData::F64(f.to_bits()));
    }
    if matches!(ty, Type::Float(FloatSize::F32, _)) {
        return Ok(InitData::F32((f as f32).to_bits()));
    }
    if !float_fits(f, ty) {
        return Err(err);
    }
    if matches!(ty, Type::Int(IntSize::IBool, _, _)) {
        return Ok(InitData::I8(BigInt::from_i128(if f == 0.0 { 0 } else { 1 })));
    }
    let v = BigInt::from_i128(f as i128);
    let sz = match ty {
        Type::Ptr(..) | Type::Fun(..) => return Err(err),
        _ => match ty {
            Type::Int(IntSize::I8, _, _) => 1,
            Type::Int(IntSize::I16, _, _) => 2,
            Type::Int(IntSize::I32, _, _) => 4,
            Type::Long(..) => 8,
            _ => 4,
        },
    };
    Ok(match sz {
        1 => InitData::I8(u_payload(&wrap_int(&v, ty), 32)),
        2 => InitData::I16(u_payload(&wrap_int(&v, ty), 32)),
        4 => InitData::I32(u_payload(&wrap_int(&v, ty), 32)),
        _ => InitData::I64(u_payload(&wrap_int(&v, ty), 64)),
    })
}

fn bigint_to_f64(v: &BigInt) -> f64 {
    match v.to_i128() {
        Some(x) => x as f64,
        None => {
            if v.signum() < 0 {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            }
        }
    }
}

fn int_range_f64(ty: &Type) -> (f64, f64) {
    // [lo, hi) for the truncating cast check
    match ty {
        Type::Int(IntSize::IBool, _, _) => (0.0, 2.0),
        Type::Int(IntSize::I8, Sign::Signed, _) => (-128.0, 128.0),
        Type::Int(IntSize::I8, Sign::Unsigned, _) => (0.0, 256.0),
        Type::Int(IntSize::I16, Sign::Signed, _) => (-32768.0, 32768.0),
        Type::Int(IntSize::I16, Sign::Unsigned, _) => (0.0, 65536.0),
        Type::Int(IntSize::I32, Sign::Signed, _) => (-2147483648.0, 2147483648.0),
        Type::Int(IntSize::I32, Sign::Unsigned, _) => (0.0, 4294967296.0),
        Type::Long(Sign::Signed, _) => (-9223372036854775808.0, 9223372036854775808.0),
        Type::Long(Sign::Unsigned, _) => (0.0, 18446744073709551616.0),
        _ => (f64::MIN, f64::MAX),
    }
}

fn bitwise(a: &BigInt, b: &BigInt, f: impl Fn(u64, u64) -> u64) -> BigInt {
    // 128-bit two's complement bitwise (constants in practice fit)
    let x = a.to_i128().unwrap_or(0) as u128;
    let y = b.to_i128().unwrap_or(0) as u128;
    let r = f(x as u64, y as u64) as u128 | (f((x >> 64) as u64, (y >> 64) as u64) as u128) << 64;
    let v = r as i128;
    BigInt::from_i128(v)
}

// ---------- elaboration: Raw -> Csyntax Expr (Ctyping/C2C) ------------

fn is_lvalue_raw(r: &Raw) -> bool {
    matches!(
        r,
        Raw::Ident(..) | Raw::Index(..) | Raw::Member(..) | Raw::Str(_) | Raw::WideStr(..) | Raw::Compound(..)
    ) || matches!(r, Raw::Unary(op, _) if op == "*")
}

impl Parser {
    pub fn elab_rvalue(&mut self, r: &Raw) -> Result<Expr, PErr> {
        if let Raw::Ident(name, ident_pos) = r { self.lookup_pos.set(*ident_pos);
            if self.lookup_var(name).is_none() {
                if let Some(v) = self.enum_val(name) {
                    self.mark_enum_ref(name);
                    return Ok(Expr::Val(
                        Value::Int(u_payload(&v, 32)),
                        t_int32(),
                    ));
                }
            }
        }
        // lvalues used as values: Evalof (Ctyping.evalof), except that
        // evalof keeps arrays/functions as ValOf of the same type (the
        // decay happens in the typing rules that consume them).
        if is_lvalue_raw(r) {
            // `Evalof` of the lvalue, string literals included (C2C
            // treats CStr through convertLvalue + evalof)
            let l = self.elab_lvalue(r)?;
            let ty = l.ty();
            return Ok(Expr::ValOf(Box::new(l), ty));
        }
        match r {
            Raw::Str(bytes) => {
                let name = self.string_literal(bytes);
                let ty = Type::Array(
                    Box::new(t_char()),
                    BigInt::from_i128(bytes.len() as i128 + 1),
                    Attr::none(),
                );
                Ok(Expr::Var(name, ty))
            }
            Raw::WideStr(codes, k) => {
                let name = self.wide_string_literal(codes, *k);
                Ok(Expr::Var(name, Self::wide_string_ty(codes.len(), *k)))
            }
            _ => self.elab_expr(r),
        }
    }

    pub fn elab_lvalue(&mut self, r: &Raw) -> Result<Expr, PErr> {
        match r {
            Raw::Compound(ty, init, uid) => self.cl_lvalue(ty, init, *uid),
            Raw::Ident(name, ident_pos) => { self.lookup_pos.set(*ident_pos);
                if (name == "__func__")
                    && self.lookup_var(name).is_none()
                    && !self.scopes.is_empty()
                {
                    // the predefined function-name array (C99 6.4.2.2):
                    // a static global named after the function, emitted
                    // by Elab for every function (kept if referenced)
                    self.cur_uses_func = true;
                    self.referenced.insert(self.cur_func_name.clone());
                    let ty = Type::Array(
                        Box::new(t_char()),
                        BigInt::from_i128(self.cur_function.len() as i128 + 1),
                        Attr::none(),
                    );
                    return Ok(Expr::Var(self.cur_func_name.clone(), ty));
                }
                // a variable shadows an enum constant of the same name
                if self.lookup_var(name).is_none() && self.enum_val(name).is_some() {
                    return Err(self.err("enum constant is not an lvalue"));
                }
                let ty = self
                    .lookup_var(name)
                    .ok_or_else(|| self.err(format!("undeclared identifier `{}`", name)))?;
                let actual = self.lookup_actual_name(name);
                self.referenced.insert(actual.clone());
                Ok(Expr::Var(actual, ty))
            }
            Raw::Str(bytes) => {
                let name = self.string_literal(bytes);
                let ty = Type::Array(
                    Box::new(t_char()),
                    BigInt::from_i128(bytes.len() as i128 + 1),
                    Attr::none(),
                );
                Ok(Expr::Var(name, ty))
            }
            Raw::WideStr(codes, k) => {
                let name = self.wide_string_literal(codes, *k);
                Ok(Expr::Var(name, Self::wide_string_ty(codes.len(), *k)))
            }
            Raw::Unary(op, e) if op == "*" => {
                let p = self.elab_rvalue(e)?;
                // Elab types `a, b` with the pointer decay of the type of
                // `b` (6.5.17) where Ctyping keeps a function type: for
                // `*(c, f)` Elab's operand is a function pointer, and
                // the `*` stays (Elab.ml 2193-2201: an `Oderef` node,
                // converted by C2C to `Ederef` of the function type)
                let mut inner: &Raw = e;
                while let Raw::Unary(o, x) = inner {
                    if o != "paren" {
                        break;
                    }
                    inner = x;
                }
                if matches!(inner, Raw::Comma(..)) {
                    if let Type::Fun(..) = p.ty() {
                        let ty = p.ty();
                        return Ok(Expr::Deref(Box::new(p), ty));
                    }
                }
                let ty = match p.ty() {
                    Type::Ptr(el, _) => *el,
                    Type::Array(el, _, _) => *el,
                    // Elab: '*' applied to a function designator has no
                    // effect, `*f` is `f` (the lvalue, not its value)
                    Type::Fun(..) => {
                        return Ok(match p {
                            Expr::ValOf(l, _) => *l,
                            p => p,
                        })
                    }
                    t => return Err(self.err(format!("cannot dereference {:?}", t))),
                };
                Ok(Expr::Deref(Box::new(p), ty))
            }
            Raw::Index(a, i) => {
                let ae = self.elab_rvalue(a)?;
                let ie = self.elab_rvalue(i)?;
                // `i[a]` where `i` is the integer: C2C (C2C.ml 1037-1040)
                // keeps the operand order, `Ctyping.ebinop Oadd i a`
                // Elab (Elab.ml 1858-1866): a pointer or array and an
                // integer, in either order
                let (pt, it) = if is_ptr(&ie.ty()) && !is_ptr(&ae.ty()) { (ie.ty(), ae.ty()) } else { (ae.ty(), ie.ty()) };
                if !matches!(pt, Type::Ptr(..) | Type::Array(..)) || !is_integer(&it) {
                    return Err(self.err("subscripted value is neither an array nor pointer"));
                }
                let el = match pt {
                    Type::Ptr(el, _) => *el,
                    Type::Array(el, _, _) => *el,
                    t => return Err(self.err(format!("subscript of non-array {:?}", t))),
                };
                let sum_ty = Type::Ptr(Box::new(el.clone()), Attr { index: true, ..Attr::none() });
                let sum = Expr::BinOp(BinOp::Add, Box::new(ae), Box::new(ie), sum_ty);
                Ok(Expr::Deref(Box::new(sum), el))
            }
            Raw::Member(e, m, arrow) => {
                // C2C: a field's base is always the *value* of the
                // containing object (evalof), recursively.
                let base = if *arrow {
                    let p = self.elab_rvalue(e)?;
                    let el = match p.ty() {
                        Type::Ptr(el, _) => *el,
                        Type::Array(el, _, _) => *el,
                        t => return Err(self.err(format!("arrow on {:?}", t))),
                    };
                    let d = Expr::Deref(Box::new(p), el);
                    let ty = d.ty();
                    Expr::ValOf(Box::new(d), ty)
                } else {
                    self.elab_rvalue(e)?
                };
                let sty = base.ty();
                if let Some(r2) = self.anon_member_access(&sty, e, m, *arrow) {
                    return self.elab_lvalue(&r2);
                }
                let tag = match &sty {
                    Type::Struct(id, _) | Type::Union(id, _) => id.clone(),
                    _ => return Err(self.err("member access on non-composite")),
                };
                let info = self
                    .composites
                    .get(&tag)
                    .ok_or_else(|| self.err(format!("unknown composite `{}`", tag)))?;
                let mty = info
                    .member_type(m)
                    .ok_or_else(|| self.err(format!("no member `{}` in `{}`", m, tag)))?;
                // Ctyping.type_of_member; in Elab typing mode, Elab's
                // member type (6.5.2.3: add_attributes_type)
                let mty = if self.elab_typing {
                    mty.add_quals(sty.quals_of_type())
                } else {
                    member_access_type(&sty, &mty)
                };
                Ok(Expr::Field(Box::new(base), m.clone(), mty))
            }
            Raw::Unary(op, e) if op == "paren" => self.elab_lvalue(e),
            _ => Err(self.err("illegal lvalue")),
        }
    }

    fn elab_expr(&mut self, r: &Raw) -> Result<Expr, PErr> {
        match r {
            Raw::BadStr(m) => Err(self.err(m.clone())),
            Raw::Compound(..) => {
                let l = self.elab_lvalue(r)?;
                let ty = l.ty();
                Ok(Expr::ValOf(Box::new(l), ty))
            }
            Raw::Ident(name, ident_pos) => { self.lookup_pos.set(*ident_pos);
                if self.lookup_var(name).is_none() {
                    if let Some(v) = self.enum_val(name) {
                        self.mark_enum_ref(name);
                        return Ok(Expr::Val(
                            Value::Int(u_payload(&v, 32)),
                            t_int32(),
                        ));
                    }
                }
                // identifiers in rvalue position go through evalof
                let l = self.elab_lvalue(r)?;
                let ty = l.ty();
                Ok(Expr::ValOf(Box::new(l), ty))
            }
            Raw::Int(v, suf) => {
                let ty = int_const_type(v, suf, suf.hex);
                // CompCert's Int/Int64 values are stored (and printed)
                // as their unsigned representatives: Int in [0, 2^32),
                // Int64 in [0, 2^64)
                let val = match &ty {
                    Type::Long(_, _) => Value::Long(u_payload(v, 64)),
                    _ => Value::Int(u_payload(v, 32)),
                };
                Ok(Expr::Val(val, ty))
            }
            // C2C.convertExpr: an integer constant of a kind narrower
            // than 8 bytes is a `Tint I32` of the kind's signedness
            // (for Elab's type, `elab_typing`: the kind's own type, e.g.
            // `u'a'` an unsigned short)
            Raw::Char(v, k) => Ok(Expr::Val(
                Value::Int(u_payload(v, 32)),
                if *k == CharKind::Int {
                    t_int32()
                } else if self.elab_typing {
                    char_kind_type(*k)
                } else {
                    t_uint()
                },
            )),
            Raw::Float(f, kind) => {
                if *kind == FloatKind::LongDouble && !self.opts.flongdouble {
                    return Err(self.err("unsupported feature: 'long double' floating-point constant"));
                }
                if *kind == FloatKind::Single {
                    Ok(Expr::Val(Value::Single((*f as f32).to_bits()), t_float()))
                } else if *kind == FloatKind::LongDouble {
                    Ok(Expr::Val(Value::Float(f.to_bits()), t_double().with_kind()))
                } else {
                    Ok(Expr::Val(Value::Float(f.to_bits()), t_double()))
                }
            }
            Raw::Str(bytes) => {
                let name = self.string_literal(bytes);
                let ty = Type::Array(
                    Box::new(t_char()),
                    BigInt::from_i128(bytes.len() as i128 + 1),
                    Attr::none(),
                );
                Ok(Expr::Var(name, ty))
            }
            Raw::WideStr(codes, k) => {
                let name = self.wide_string_literal(codes, *k);
                Ok(Expr::Var(name, Self::wide_string_ty(codes.len(), *k)))
            }
            Raw::Unary(op, e) => match op.as_str() {
                "paren" => self.elab_rvalue(e),
                "+" => {
                    // no node in C2C; Elab requires an arithmetic operand
                    let a = self.elab_rvalue(e)?;
                    if self.elab_typing {
                        self.need_value(&a.ty(), "invalid argument type to unary '+'")?;
                    }
                    self.elab_operand_check(r, is_arith(&a.ty()), "invalid argument type to unary '+'")?;
                    // over a `,` expression: Elab's `EUnop(Oplus, ..)` node
                    // blocks `Cutil.ecomma`'s re-association (dropped later)
                    Ok(if matches!(a, Expr::Comma(..)) && !self.elab_typing { Expr::Plus(Box::new(a)) } else { a })
                }
                "-" => {
                    let a = self.elab_rvalue(e)?;
                    self.need_value(&a.ty(), "operator prefix -")?;
                    self.elab_operand_check(r, is_arith(&a.ty()), "invalid argument type to unary '-'")?;
                    let ty = promote(&a.ty());
                    Ok(Expr::UnOp(UnOp::Neg, Box::new(a), ty))
                }
                "!" => {
                    let a = self.elab_rvalue(e)?;
                    self.need_value(&a.ty(), "operator !")?;
                    self.elab_operand_check(r, is_elab_scalar(&a.ty()), "invalid argument type to unary '!'")?;
                    Ok(Expr::UnOp(UnOp::NotBool, Box::new(a), t_int32()))
                }
                "~" => {
                    let a = self.elab_rvalue(e)?;
                    self.need_value(&a.ty(), "operator ~")?;
                    self.elab_operand_check(r, is_integer(&a.ty()), "invalid argument type to unary '~'")?;
                    let ty = promote(&a.ty());
                    Ok(Expr::UnOp(UnOp::NotInt, Box::new(a), ty))
                }
                "&" => {
                    // Elab (6.5.3.2): not of a bit-field
                    if self.is_bitfield_raw(e) {
                        return Err(self.err("address of bit-field requested"));
                    }
                    let l = self.elab_lvalue(e)?;
                    // Elab (6.5.3.2): no address of a bit-field or of a
                    // `register` variable
                    if self.is_bitfield_access(&l) {
                        return Err(self.err("address of bit-field requested"));
                    }
                    if let Expr::Var(n, _) = &l {
                        if self.register_vars.contains(n) {
                            return Err(self.err("address of register variable requested"));
                        }
                    }
                    let ty = Type::Ptr(Box::new(l.ty()), Attr::none());
                    Ok(Expr::AddrOf(Box::new(l), ty))
                }
                "*" => {
                    let l = self.elab_lvalue(r)?;
                    let ty = l.ty();
                    Ok(Expr::ValOf(Box::new(l), ty))
                }
                "++" | "--" => {
                    // Ctyping.epreincr/epredecr: assignop with the
                    // int32 constant 1, whatever the operand's type;
                    // its result type is the promoted operation type
                    let l = self.elab_lvalue(e)?;
                    let ty = l.ty();
                    self.need_value(&ty, "operator +")?;
                    self.check_ptr_arith(&ty, e)?;
                    self.check_modifiable(r, e, &l)?;
                    let one = Expr::Val(Value::Int(BigInt::one()), t_int32());
                    let tres = binop_result(
                        if op == "++" { "+" } else { "-" },
                        &ty,
                        &t_int32(),
                    );
                    Ok(Expr::AssignOp(
                        if op == "++" { BinOp::Add } else { BinOp::Sub },
                        Box::new(l),
                        Box::new(one),
                        tres,
                        ty,
                    ))
                }
                _ => Err(self.err(format!("bad unary operator {}", op))),
            },
            Raw::Post(op, e) => {
                let l = self.elab_lvalue(e)?;
                let ty = l.ty();
                self.need_value(&ty, "operator +")?;
                self.check_ptr_arith(&ty, e)?;
                self.check_modifiable(r, e, &l)?;
                Ok(Expr::PostIncr(op == "++", Box::new(l), ty))
            }
            Raw::Bin(op, a, b) => {
                let op = op.as_str();
                if op == "&&" || op == "||" {
                    let x = self.elab_rvalue(a)?;
                    let y = self.cl_framed(b)?;
                    self.need_value(&x.ty(), "not a boolean")?;
                    self.need_value(&y.ty(), "not a boolean")?;
                    self.elab_operand_check(
                        r,
                        is_elab_scalar(&x.ty()) && is_elab_scalar(&y.ty()),
                        "invalid operands to a logical operator",
                    )?;
                    return Ok(if op == "&&" {
                        Expr::SeqAnd(Box::new(x), Box::new(y), t_int32())
                    } else {
                        Expr::SeqOr(Box::new(x), Box::new(y), t_int32())
                    });
                }
                let x = self.elab_rvalue(a)?;
                let y = self.elab_rvalue(b)?;
                let bop = match op {
                    "+" => BinOp::Add,
                    "-" => BinOp::Sub,
                    "*" => BinOp::Mul,
                    "/" => BinOp::Div,
                    "%" => BinOp::Mod,
                    "&" => BinOp::And,
                    "|" => BinOp::Or,
                    "^" => BinOp::Xor,
                    "<<" => BinOp::Shl,
                    ">>" => BinOp::Shr,
                    "==" => BinOp::Eq,
                    "!=" => BinOp::Ne,
                    "<" => BinOp::Lt,
                    ">" => BinOp::Gt,
                    "<=" => BinOp::Le,
                    ">=" => BinOp::Ge,
                    _ => return Err(self.err(format!("bad binary operator {}", op))),
                };
                let tx = x.ty();
                let tyy = y.ty();
                self.need_value(&tx, &format!("operator {}", op))?;
                self.need_value(&tyy, &format!("operator {}", op))?;
                self.elab_operand_check(r, elab_binop_ok(op, &tx, &tyy), "invalid operands to binary operator")?;
                if op == "+" || op == "-" {
                    // Elab's check_ptr_arith (binary '+' / '-')
                    match (is_ptr(&tx), is_ptr(&tyy)) {
                        (true, false) => self.check_ptr_arith(&tx, a)?,
                        (false, true) if op == "+" => self.check_ptr_arith(&tyy, b)?,
                        (true, true) if op == "-" => {
                            self.check_ptr_arith(&tx, a)?;
                            self.check_ptr_arith(&tyy, b)?;
                            // Elab (6.5.6): pointers to compatible types
                            if self.elab_typing || (!has_cond(a) && !has_cond(b)) {
                                let el = |t: &Type| match t {
                                    Type::Ptr(e, _) | Type::Array(e, _, _) => (**e).clone(),
                                    t => t.clone(),
                                };
                                if !elab_compatible(&el(&tx), &el(&tyy)) {
                                    return Err(self.err("not pointers to compatible types"));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let rt = binop_result(op, &tx, &tyy);
                // Elab (6.5.8, 6.5.9): an integer literal 0 (any kind,
                // character constants included) compared to a pointer
                // is replaced by `Cutil.nullconst`, `(void *) 0`
                let (x, y) = if matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=") {
                    let null = || {
                        Expr::Cast(
                            Box::new(Expr::Val(Value::Int(BigInt::zero()), t_int32())),
                            Type::Ptr(Box::new(t_void()), Attr::none()),
                        )
                    };
                    if is_ptr(&tx) && !is_ptr(&tyy) && is_literal_0(b) && self.elab_is_ptr(a, &tx)? {
                        (x, null())
                    } else if is_ptr(&tyy) && !is_ptr(&tx) && is_literal_0(a) && self.elab_is_ptr(b, &tyy)? {
                        (null(), y)
                    } else {
                        (x, y)
                    }
                } else {
                    (x, y)
                };
                Ok(Expr::BinOp(bop, Box::new(x), Box::new(y), rt))
            }
            Raw::Tern(c, a, b) => {
                let ce = self.elab_rvalue(c)?;
                let ae = self.cl_framed(a)?;
                let be = self.cl_framed(b)?;
                self.need_value(&ce.ty(), "not a boolean")?;
                // Elab (Elab.ml 2306-2307): the condition has a scalar type
                if matches!(ce.ty(), Type::Struct(..) | Type::Union(..)) {
                    return Err(self.err("first argument of '?:' is not a scalar type"));
                }
                // Elab (6.5.15) on the decayed arm types: a literal 0
                // against a pointer becomes the null constant
                // `(void *) 0` (Cutil.nullconst); any other pointer /
                // integer mix is rejected (combine_types fails).
                let null = || {
                    Expr::Cast(
                        Box::new(Expr::Val(Value::Int(BigInt::zero()), t_int32())),
                        Type::Ptr(Box::new(t_void()), Attr::none()),
                    )
                };
                let (ta0, tb0) = (ae.ty(), be.ty());
                let (ta, tb) = (typeconv(&ta0), typeconv(&tb0));
                let int_like = |t: &Type| matches!(t, Type::Int(..) | Type::Long(..));
                // (Elab's arm types decide: `__builtin_expect(p, c)` is a
                // `long` there; C2C then types the conditional with
                // Ctyping, a pointer and an integer giving the pointer)
                let elab_ptrs = (is_ptr(&ta) && self.elab_is_ptr(a, &ta)?, is_ptr(&tb) && self.elab_is_ptr(b, &tb)?);
                let (ae, be) = match (&ta, &tb) {
                    (Type::Ptr(..), t) | (t, Type::Ptr(..)) if int_like(t) && !elab_ptrs.0 && !elab_ptrs.1 => (ae, be),
                    (Type::Ptr(..), Type::Ptr(..)) => (ae, be),
                    (Type::Ptr(..), t) if int_like(t) => {
                        if !is_literal_0(b) {
                            return Err(self.err("the second and third argument of '?:' have incompatible types"));
                        }
                        (ae, null())
                    }
                    (t, Type::Ptr(..)) if int_like(t) => {
                        if !is_literal_0(a) {
                            return Err(self.err("the second and third argument of '?:' have incompatible types"));
                        }
                        (null(), be)
                    }
                    _ => (ae, be),
                };
                let mut rt = cond_result(&ae.ty(), &be.ty()).ok_or_else(|| {
                    self.err("the second and third argument of '?:' have incompatible types")
                })?;
                if self.elab_typing {
                    // (the arms were elaborated in the same mode: their
                    // types are Elab's too)
                    rt = elab_cond_type(a, b, &ta0, &tb0).unwrap_or(rt);
                }
                Ok(Expr::Cond(Box::new(ce), Box::new(ae), Box::new(be), rt))
            }
            Raw::Assign(bop, l, rhs) => {
                let le = self.elab_lvalue(l)?;
                let re = self.elab_rvalue(rhs)?;
                let lty = le.ty();
                // Ctyping.eassign / eassignop: check_cast, type_binop
                if !matches!(lty, Type::Void(_)) {
                    self.need_value(&re.ty(), "illegal cast")?;
                }
                if bop.is_some() {
                    self.need_value(&lty, "operator")?;
                }
                self.check_modifiable(r, l, &le)?;
                if bop.is_none() && self.elab_check_here(r) && !assign_compatible(&re.ty(), &lty) {
                    return Err(self.err("assigning from an incompatible type"));
                }
                // Elab elaborates `l op r` (Elab.ml 2383): the checks of
                // binary `+` / `-` on either operand
                let rty = re.ty();
                match (bop.as_deref(), is_ptr(&lty), is_ptr(&rty)) {
                    (Some("+=") | Some("-="), true, false) => self.check_ptr_arith(&lty, l)?,
                    (Some("+="), false, true) => self.check_ptr_arith(&rty, rhs)?,
                    (Some("-="), true, true) => {
                        self.check_ptr_arith(&lty, l)?;
                        self.check_ptr_arith(&rty, rhs)?;
                        let el = |t: &Type| match t {
                            Type::Ptr(e, _) | Type::Array(e, _, _) => (**e).clone(),
                            t => t.clone(),
                        };
                        if !elab_compatible(&el(&lty), &el(&rty)) {
                            return Err(self.err("not pointers to compatible types"));
                        }
                    }
                    _ => {}
                }
                match bop {
                    None => Ok(Expr::Assign(Box::new(le), Box::new(re), lty)),
                    Some(opstr) => {
                        let bop = match opstr.as_str() {
                            "+=" => BinOp::Add,
                            "-=" => BinOp::Sub,
                            "*=" => BinOp::Mul,
                            "/=" => BinOp::Div,
                            "%=" => BinOp::Mod,
                            "&=" => BinOp::And,
                            "|=" => BinOp::Or,
                            "^=" => BinOp::Xor,
                            "<<=" => BinOp::Shl,
                            ">>=" => BinOp::Shr,
                            _ => return Err(self.err("bad assignment operator")),
                        };
                        let opname = match bop {
                            BinOp::Add => "+",
                            BinOp::Sub => "-",
                            BinOp::Mul => "*",
                            BinOp::Div => "/",
                            BinOp::Mod => "%",
                            BinOp::And => "&",
                            BinOp::Or => "|",
                            BinOp::Xor => "^",
                            BinOp::Shl => "<<",
                            _ => ">>",
                        };
                        // Elab elaborates `l op r` first (its operand
                        // checks), then checks the assignment of the
                        // result to `l`
                        self.elab_operand_check(
                            r,
                            elab_binop_ok(opname, &lty, &re.ty()),
                            "invalid operands to a compound assignment",
                        )?;
                        let tres = binop_result(
                            match bop {
                                BinOp::Add => "+",
                                BinOp::Sub => "-",
                                BinOp::Mul => "*",
                                BinOp::Div => "/",
                                BinOp::Mod => "%",
                                BinOp::And => "&",
                                BinOp::Or => "|",
                                BinOp::Xor => "^",
                                BinOp::Shl => "<<",
                                BinOp::Shr => ">>",
                                _ => "+",
                            },
                            &lty,
                            &re.ty(),
                        );
                        if self.elab_check_here(r) && !assign_compatible(&tres, &lty) {
                            return Err(self.err("assigning from an incompatible type"));
                        }
                        Ok(Expr::AssignOp(bop, Box::new(le), Box::new(re), tres, lty))
                    }
                }
            }
            Raw::Call(f, args) => self.elab_call(f, args),
            Raw::Cast(ty, e) => {
                let a = self.elab_rvalue(e)?;
                // Ctyping.ecast: check_cast (a `void` value only to `void`)
                if !matches!(ty, Type::Void(_)) {
                    self.need_value(&a.ty(), "illegal cast")?;
                }
                // Elab (6.5.4): `Cutil.valid_cast`
                if self.elab_check_here(r) && !cast_compatible(&a.ty(), ty) {
                    return Err(self.err("invalid cast"));
                }
                Ok(Expr::Cast(Box::new(a), ty.clone()))
            }
            Raw::SizeofTy(ty) => {
                self.check_sizeof_type(ty)?;
                Ok(Expr::SizeOf(ty.clone(), t_size()))
            }
            Raw::SizeofEx(e) => {
                let inner = match &**e {
                    Raw::Unary(op, inner) if op == "paren" => &**inner,
                    other => other,
                };
                self.sizeof_depth += 1;
                let ty = self.typeof_elab(inner, |p, r| p.typeof_noeval(r));
                let bf = if ty.is_ok() { self.check_sizeof_bitfield(inner) } else { Ok(()) };
                self.sizeof_depth -= 1;
                let ty = ty?;
                bf?;
                self.check_sizeof_type(&ty)?;
                // C2C converts the operand's type (`Esizeof`): without
                // -flongdouble, a `long double` one is unsupported
                if !self.opts.flongdouble && raw_is_long_double(inner) {
                    return Err(self.err("unsupported feature: 'long double' type"));
                }
                Ok(Expr::SizeOf(ty, t_size()))
            }
            Raw::AlignofTy(ty) => {
                self.check_alignof_type(ty)?;
                Ok(Expr::AlignOf(ty.clone(), t_size()))
            }
            Raw::Index(..) | Raw::Member(..) => {
                let l = self.elab_lvalue(r)?;
                let ty = l.ty();
                Ok(Expr::ValOf(Box::new(l), ty))
            }
            Raw::Comma(a, b) => {
                let x = self.elab_rvalue(a)?;
                let y = self.cl_framed(b)?;
                let ty = y.ty();
                // Elab (6.5.17) types `a, b` with `pointer_decay` of the
                // type of `b`; Ctyping.ecomma keeps it
                let ty = match ty {
                    Type::Array(el, _, _) if self.elab_typing => Type::Ptr(el, Attr::none()),
                    Type::Fun(..) if self.elab_typing => t_ptr(ty),
                    ty => ty,
                };
                Ok(Expr::Comma(Box::new(x), Box::new(y), ty))
            }
        }
    }

    pub fn typeof_noeval(&mut self, r: &Raw) -> Result<Type, PErr> {
        // type of an expression without forcing string registration for
        // sizeof's operand (its elaboration does not evaluate it, but the
        // strings inside would still be interned by the lexer/parser in
        // CompCert; our fused version elaborates only for the type and
        // drops the expression -- strings: register them to stay close).
        match r {
            Raw::Compound(ty, _, _) => Ok(ty.clone()),
            Raw::Ident(name, ident_pos) => { self.lookup_pos.set(*ident_pos);
                // (a variable shadows an enumerator, as in `elab_rvalue`)
                if self.lookup_var(name).is_none() && self.enum_val(name).is_some() {
                    return Ok(t_int32());
                }
                // `__func__`, entered by Elab.elab_fundef (Elab.ml
                // 2895-2898) in the function's scope, as in `elab_lvalue`
                if (name == "__func__")
                    && self.lookup_var(name).is_none()
                    && !self.scopes.is_empty()
                {
                    return Ok(Type::Array(
                        Box::new(t_char()),
                        BigInt::from_i128(self.cur_function.len() as i128 + 1),
                        Attr::none(),
                    ));
                }
                self.lookup_var(name)
                    .ok_or_else(|| self.err(format!("undeclared identifier `{}`", name)))
            }
            // Elab `type_of_constant`: the type depends on the value
            Raw::Int(v, suf) => Ok(int_const_type(v, suf, suf.hex)),
            // Elab's type (`char16_t` is `unsigned short`); Ctyping's
            // is the converted constant's
            Raw::Char(_, k) => Ok(if self.elab_typing || *k == CharKind::Int {
                char_kind_type(*k)
            } else {
                t_uint()
            }),
            Raw::Float(_, kind) => Ok(match kind {
                FloatKind::Single => t_float(),
                FloatKind::LongDouble => t_double().with_kind(),
                _ => t_double(),
            }),
            Raw::Str(bytes) => {
                let _ = self.string_literal(bytes);
                Ok(Type::Array(
                    Box::new(t_char()),
                    BigInt::from_i128(bytes.len() as i128 + 1),
                    Attr::none(),
                ))
            }
            Raw::WideStr(codes, k) => {
                let _ = self.wide_string_literal(codes, *k);
                Ok(Self::wide_string_ty(codes.len(), *k))
            }
            Raw::Index(a, b) => {
                // Elab (6.5.2.1): either operand may be the pointer
                let at = self.typeof_noeval(a)?;
                let bt = self.typeof_noeval(b)?;
                match (at, bt) {
                    (Type::Array(el, _, _) | Type::Ptr(el, _), t) if is_integer(&t) => Ok(*el),
                    (t, Type::Array(el, _, _) | Type::Ptr(el, _)) if is_integer(&t) => Ok(*el),
                    _ => Err(self.err("subscripted value is neither an array nor pointer")),
                }
            }
            Raw::Member(e, m, arrow) => {
                let mut t = self.typeof_noeval(e)?;
                if *arrow {
                    t = match t {
                        Type::Ptr(el, _) => *el,
                        Type::Array(el, _, _) => *el,
                        _ => return Err(self.err("arrow on non-pointer")),
                    };
                }
                if let Some(r2) = self.anon_member_access(&t, e, m, *arrow) {
                    return self.typeof_noeval(&r2);
                }
                let tag = match &t {
                    Type::Struct(id, _) | Type::Union(id, _) => id.clone(),
                    _ => return Err(self.err("member of non-composite")),
                };
                let info = self
                    .composites
                    .get(&tag)
                    .ok_or_else(|| self.err("unknown composite"))?;
                // Elab (6.5.2.3): the qualifiers of the composite are
                // added to the member type (add_attributes_type)
                info.member_type(m)
                    .map(|mt| mt.add_quals(t.quals_of_type()))
                    .ok_or_else(|| self.err("no such member"))
            }
            Raw::Unary(op, e) => match op.as_str() {
                "*" => {
                    let t = self.typeof_noeval(e)?;
                    match t {
                        Type::Ptr(el, _) => Ok(*el),
                        Type::Array(el, _, _) => Ok(*el),
                        Type::Fun(..) => Ok(t),
                        _ => Err(self.err("deref of non-pointer")),
                    }
                }
                "&" => Ok(t_ptr(self.typeof_noeval(e)?)),
                "paren" => self.typeof_noeval(e),
                // Elab: `!` is `int`; `++`/`--` keep the operand's type
                // (elab_pre_post_incr_decr); `+`, `-`, `~` give its unary
                // conversion
                "!" => {
                    self.typeof_noeval(e)?;
                    Ok(t_int32())
                }
                "++" | "--" => self.typeof_incr_operand(e),
                // (Elab.elab_unary: `+` and `-` need an arithmetic
                // operand, `~` an integer one, before any decay)
                _ => {
                    let t = self.typeof_noeval(e)?;
                    let ok = match op.as_str() {
                        "~" => matches!(t, Type::Int(..) | Type::Long(..)),
                        "+" | "-" => is_arith(&t),
                        _ => true,
                    };
                    if !ok {
                        return Err(self.err(format!("invalid argument type to unary '{}'", op)));
                    }
                    Ok(unary_conversion(&t))
                }
            },
            Raw::Post(_, e) => self.typeof_incr_operand(e),
            _ => {
                // type-only elaboration, in the caller's typing mode
                // (Elab's for a `sizeof` operand, see `typeof_elab`)
                let e = self.elab_rvalue(r)?;
                Ok(e.ty())
            }
        }
    }

    /// A `void` operand where a value is needed: the retyping error of
    /// the `Ctyping` smart constructors (`type_unop`, `type_binop`,
    /// `check_bool`, `check_cast`), and the corresponding Elab check
    /// when elaborating in Elab typing mode.  The two typings differ only
    /// through conditional expressions: `*(c ? ip : 0)` is `void` for
    /// Ctyping, `*(c ? lp : llp)` for Elab.
    pub fn need_value(&self, t: &Type, what: &str) -> Result<(), PErr> {
        if matches!(t, Type::Void(_)) {
            return Err(self.err(format!("retyping error: {}", what)));
        }
        Ok(())
    }

    /// Elab's `check_ptr_arith` (Elab.ml 1794-1802) on the pointer type
    /// `t` of the operand `r`: no arithmetic on a pointer to `void`, to a
    /// function or to an incomplete composite.  The check reads Elab's
    /// type; in Ctyping mode it is done only when `r` contains no
    /// conditional expression (then both typings agree; otherwise the
    /// full expression is elaborated again in Elab mode, `elab_full`).
    fn check_ptr_arith(&self, t: &Type, r: &Raw) -> Result<(), PErr> {
        if !self.elab_typing && has_cond(r) {
            return Ok(());
        }
        let el = match t {
            Type::Ptr(el, _) | Type::Array(el, _, _) => &**el,
            _ => return Ok(()),
        };
        let ok = match el {
            Type::Fun(..) => false,
            el => self.is_complete(el),
        };
        if ok {
            Ok(())
        } else {
            Err(self.err("illegal arithmetic on a pointer to void, a function or an incomplete type"))
        }
    }

    /// `sizeof` of an incomplete type (`void`, a function type, an
    /// incomplete composite) is an error (Elab.ml 2083-2096).
    /// `Cutil.is_bitfield` of the operand `e` (parentheses dropped, as in
    /// Elab's tree): a member access to a bit-field.
    pub fn is_bitfield_raw(&mut self, e: &Raw) -> bool {
        let mut e = e;
        while let Raw::Unary(op, x) = e {
            if op != "paren" {
                break;
            }
            e = x;
        }
        let Raw::Member(base, m, arrow) = e else { return false };
        self.sizeof_depth += 1;
        let bt = self.typeof_elab(base, |p, r| p.typeof_noeval(r));
        self.sizeof_depth -= 1;
        let sty = match (bt, *arrow) {
            (Ok(Type::Ptr(el, _) | Type::Array(el, _, _)), true) => *el,
            (Ok(t), false) => t,
            _ => return false,
        };
        let (mut tag, mut name) = match &sty {
            Type::Struct(t, _) | Type::Union(t, _) => (t.clone(), m.clone()),
            _ => return false,
        };
        // through anonymous members: the last link
        if let Some(chain) = self.member_chain(&tag, m) {
            for link in &chain[..chain.len().saturating_sub(1)] {
                match self.composites.get(&tag).and_then(|c| c.member_type(link)) {
                    Some(Type::Struct(t, _) | Type::Union(t, _)) => tag = t,
                    _ => return false,
                }
            }
            if let Some(last) = chain.last() {
                name = last.clone();
            }
        }
        matches!(self.composites.get(&tag).and_then(|c| c.member(&name)), Some((_, _, Some(_))))
    }

    /// Elab (EXPR_SIZEOF): not of a bit-field.
    pub fn check_sizeof_bitfield(&mut self, e: &Raw) -> Result<(), PErr> {
        if self.is_bitfield_raw(e) {
            return Err(self.err("invalid application of 'sizeof' to a bit-field"));
        }
        Ok(())
    }

    /// Elab (ALIGNOF): not of an incomplete type.
    pub fn check_alignof_type(&self, t: &Type) -> Result<(), PErr> {
        if !self.is_complete(t) {
            return Err(self.err("invalid application of 'alignof' to an incomplete type"));
        }
        Ok(())
    }

    pub fn check_sizeof_type(&self, t: &Type) -> Result<(), PErr> {
        if matches!(t, Type::Fun(..)) {
            return Err(self.err("invalid application of 'sizeof' to a function type"));
        }
        if !self.is_complete(t) {
            return Err(self.err("invalid application of 'sizeof' to an incomplete type"));
        }
        self.sizeof(t).map(|_| ())
    }

    /// A member access to a bit-field (`Cutil.is_bitfield`).
    fn is_bitfield_access(&self, e: &Expr) -> bool {
        if let Expr::Field(b, m, _) = e {
            if let Type::Struct(id, _) | Type::Union(id, _) = b.ty() {
                if let Some(c) = self.composites.get(&id) {
                    return c.def.members.iter().any(|x| matches!(x, Member::Bitfield(n, ..) if n == m));
                }
            }
        }
        false
    }

    /// `not (Cutil.incomplete_type env t)` (Cutil.ml 655-661): `void`,
    /// an array of unknown size (`Attr::ekind`) or of incomplete
    /// elements, an incomplete composite are incomplete.
    pub fn is_complete(&self, t: &Type) -> bool {
        match t {
            Type::Void(_) => false,
            Type::Array(el, _, a) => !a.ekind && self.is_complete(el),
            Type::Struct(id, _) | Type::Union(id, _) => {
                self.composites.get(id).map_or(false, |c| c.complete)
            }
            _ => true,
        }
    }

    /// Whether Elab's checks can read the types of the elaboration of
    /// `r` in the current mode: in Elab typing mode, or when `r` contains
    /// no conditional expression (then the two typings agree; otherwise
    /// the Elab-mode pass of `elab_full` does the checks).
    fn elab_check_here(&self, r: &Raw) -> bool {
        self.elab_typing || !has_cond(r)
    }

    /// An Elab operand check (`is_arith_type`, `is_integer_type`,
    /// `is_scalar_type`, the pointer cases of `+`, `-` and comparisons).
    fn elab_operand_check(&self, r: &Raw, ok: bool, msg: &str) -> Result<(), PErr> {
        if !ok && self.elab_check_here(r) {
            return Err(self.err(msg));
        }
        Ok(())
    }

    /// `Cutil.is_modifiable_lvalue` (Cutil.ml 1036-1071) on the target
    /// `l` (elaborated as `le`) of the assignment or increment `r`: an
    /// lvalue (a `.` access of a non-lvalue is not one), of a complete
    /// type that is neither an array nor a function, not `const`, and
    /// not a composite with a `const` member (`is_const_type`).
    fn check_modifiable(&self, r: &Raw, l: &Raw, le: &Expr) -> Result<(), PErr> {
        if !self.elab_check_here(r) {
            return Ok(());
        }
        fn raw_lvalue(r: &Raw) -> bool {
            match r {
                Raw::Unary(op, x) if op == "paren" => raw_lvalue(x),
                Raw::Ident(..) | Raw::Str(_) | Raw::WideStr(..) | Raw::Index(..) | Raw::Compound(..) => true,
                Raw::Unary(op, _) => op == "*",
                Raw::Member(_, _, true) => true,
                Raw::Member(b, _, false) => raw_lvalue(b),
                _ => false,
            }
        }
        fn lv_const(e: &Expr) -> bool {
            e.ty().quals_of_type().konst
                || match e {
                    Expr::Field(b, _, _) | Expr::ValOf(b, _) => lv_const(b),
                    _ => false,
                }
        }
        let t = le.ty();
        let ok = raw_lvalue(l)
            && !matches!(t, Type::Array(..) | Type::Fun(..))
            && self.is_complete(&t)
            && !lv_const(le)
            && !self.has_const_member(&t);
        if ok {
            Ok(())
        } else {
            Err(self.err("expression is not assignable"))
        }
    }

    /// `Cutil.is_const_type` on a composite: a member (recursively) is
    /// `const`.
    fn has_const_member(&self, t: &Type) -> bool {
        match t {
            Type::Struct(id, _) | Type::Union(id, _) => match self.composites.get(id) {
                Some(c) => c.def.members.iter().any(|m| match m {
                    Member::Plain(_, mt) => mt.quals_of_type().konst || self.has_const_member(mt),
                    Member::Bitfield(_, _, _, a, _, _) => a.konst,
                }),
                None => false,
            },
            Type::Array(el, _, _) => self.has_const_member(el),
            _ => false,
        }
    }

    /// Elab's `check_init_type` (Elab.ml 1345-1359) on a scalar leaf of
    /// an initializer of type `ty` whose Elab type is `et`: an error
    /// unless `valid_assignment` or `valid_cast`.  (A composite target
    /// is judged only against a composite value.)
    pub fn check_init_type(&self, et: &Type, ty: &Type) -> Result<(), PErr> {
        let judged = match ty {
            Type::Array(..) => false,
            Type::Struct(..) | Type::Union(..) => matches!(et, Type::Struct(..) | Type::Union(..)),
            _ => true,
        };
        if judged && !assign_compatible(et, ty) {
            return Err(self.err("initializer has an incompatible type"));
        }
        Ok(())
    }

    /// The Elab type of the initializer expression `raw` of a static
    /// variable, for `check_init_type`, without recording references
    /// (the constant evaluation and the reference walk of `main.rs` do).
    /// Elab's `check_init_type` of an initializer expression `raw` for a
    /// scalar or composite object of type `ty` (Elab.elab_single): its
    /// Elab type, the elaboration leaving no references behind.
    pub fn check_init_raw(&mut self, ty: &Type, raw: &Raw) -> Result<(), PErr> {
        let saved = (self.refs_of.clone(), self.pending_refs.clone(), self.referenced.clone());
        let et = self.typeof_elab(raw, |p, r| p.typeof_noeval(r));
        (self.refs_of, self.pending_refs, self.referenced) = saved;
        let et = default_init_decay(&et?);
        self.check_init_type(&et, ty)
    }

    /// A full expression (of an expression statement, `return`, a
    /// controlling expression, a local initializer): elaborated with
    /// Ctyping's types, and, when it contains a conditional expression,
    /// elaborated again in Elab typing mode, for Elab's checks (which
    /// read Elab's types).  Returns the expression and its Elab type.
    pub fn elab_full(&mut self, r: &Raw) -> Result<(Expr, Type), PErr> {
        // Unblock.expand_expr: a full expression (statement level, or a
        // leaf of an initializer) is a frame for the assignments of its
        // compound literals; at statement level, also their session
        let mut order = Vec::new();
        cl_order_raw(r, &mut order);
        let top = !order.is_empty() && self.cl_begin(order);
        let e = self.cl_framed(r);
        if top {
            self.cl_end(None);
        }
        let e = e?;
        let et = if !self.elab_typing && has_cond(r) {
            self.typeof_elab(r, |p, r| Ok(p.elab_rvalue(r)?.ty()))?
        } else {
            e.ty()
        };
        Ok((e, et))
    }

    /// A controlling expression (`if`, loops): `Ctyping.sifthenelse` and
    /// co. check `check_bool`, Elab a scalar type.
    fn elab_controlling(&mut self, r: &Raw) -> Result<Expr, PErr> {
        let (e, et) = self.elab_full(r)?;
        for t in [&e.ty(), &et] {
            if matches!(t, Type::Void(_) | Type::Struct(..) | Type::Union(..)) {
                return Err(self.err("retyping error: not a boolean"));
            }
        }
        Ok(e)
    }

    /// The type of the operand of `++` / `--` (Elab's
    /// `elab_pre_post_incr_decr`: a scalar lvalue).
    fn typeof_incr_operand(&mut self, e: &Raw) -> Result<Type, PErr> {
        let mut inner = e;
        while let Raw::Unary(op, x) = inner {
            if op != "paren" {
                break;
            }
            inner = x;
        }
        if !is_lvalue_raw(inner) {
            return Err(self.err("expression is not assignable"));
        }
        let t = self.typeof_noeval(e)?;
        if !matches!(t, Type::Int(..) | Type::Long(..) | Type::Float(..) | Type::Ptr(..)) {
            return Err(self.err("cannot increment or decrement a value of this type"));
        }
        // (Elab.elab_pre_post_incr_decr: check_ptr_arith)
        if is_ptr(&t) {
            self.check_ptr_arith(&t, e)?;
        }
        Ok(t)
    }

    /// Whether Elab's type of `r`, of Ctyping type `t` here, is a pointer
    /// (it is not for `__builtin_expect(p, c)`, of type `long` in Elab).
    fn elab_is_ptr(&mut self, r: &Raw, t: &Type) -> Result<bool, PErr> {
        if self.elab_typing || !has_cond(r) {
            return Ok(is_ptr(t));
        }
        let et = self.typeof_elab(r, |p, r| Ok(p.elab_rvalue(r)?.ty()))?;
        Ok(is_ptr(&typeconv(&et)))
    }

    /// Elab's type (`etyp`) of the source expression `r`, elaborated as
    /// `e`: C2C reads it for the argument types of the `printf` builtin
    /// and of `__builtin_annot`.  It differs from the Ctyping type of `e`
    /// only through conditional expressions (`elab_cond_type`); when `r`
    /// contains one, `r` is elaborated again for its type only, in Elab
    /// typing mode (idempotent: string literals are shared, references
    /// already marked).
    fn etyp(&mut self, r: &Raw, e: &Expr) -> Result<Type, PErr> {
        if !has_cond(r) {
            return Ok(e.ty());
        }
        self.typeof_elab(r, |p, r| Ok(p.elab_rvalue(r)?.ty()))
    }

    /// Elab folds `__builtin_offsetof(ty, designator)` to an
    /// unsigned-long constant: the byte offset of the designated
    /// member (nested `.name` / `[k]` designators allowed).
    /// Elab folds `__builtin_offsetof` to an integer constant: nothing
    /// in it (the type, the designator) is referenced (Cleanup).
    pub fn offsetof_of(&mut self, ty: &Type, desig: &Raw) -> Result<BigInt, PErr> {
        self.no_refs += 1;
        let r = self.offsetof_of_inner(ty, desig);
        self.no_refs -= 1;
        r
    }

    fn offsetof_of_inner(&mut self, ty: &Type, desig: &Raw) -> Result<BigInt, PErr> {
        fn member_of(p: &mut Parser, ty: &Type, name: &str) -> Result<(i128, Type), PErr> {
            match ty {
                Type::Struct(id, _) | Type::Union(id, _)
                    if p.member_chain(id, name).map_or(false, |c| c.len() > 1) =>
                {
                    // through anonymous members
                    let chain = p.member_chain(id, name).unwrap();
                    let (mut ofs, mut t) = (0, ty.clone());
                    for n in &chain {
                        let (o, t2) = member_of(p, &t, n)?;
                        ofs += o;
                        t = t2;
                    }
                    Ok((ofs, t))
                }
                Type::Struct(id, _) | Type::Union(id, _) => {
                    let info = p
                        .composites
                        .get(id)
                        .cloned()
                        .ok_or_else(|| p.err(format!("incomplete type in offsetof")))?;
                    let (_, ofs, _) = info
                        .member(name)
                        .ok_or_else(|| p.err(format!("no member `{}` in offsetof", name)))?;
                    let mty = info
                        .member_type(name)
                        .ok_or_else(|| p.err(format!("no member `{}` in offsetof", name)))?;
                    // Cutil.offsetof: Elab's layout (0 in a union)
                    let ofs = if matches!(ty, Type::Union(..)) {
                        0
                    } else {
                        p.elab_ci
                            .get(id)
                            .and_then(|c| c.offsets.iter().find(|(n, _)| n == name).map(|(_, o)| *o))
                            .unwrap_or(*ofs)
                    };
                    Ok((ofs, mty))
                }
                _ => Err(p.err("offsetof of non-composite")),
            }
        }
        fn go(p: &mut Parser, ty: &Type, desig: &Raw) -> Result<(i128, Type), PErr> {
            match desig {
                Raw::Unary(op, inner) if op == "paren" => go(p, ty, inner),
                Raw::Ident(name, _) => member_of(p, ty, name),
                Raw::Member(base, name, _) => {
                    let (o1, t1) = go(p, ty, base)?;
                    let (o2, t2) = member_of(p, &t1, name)?;
                    Ok((o1 + o2, t2))
                }
                Raw::Index(base, idx) => {
                    let (o, t) = go(p, ty, base)?;
                    let el = match &t {
                        Type::Array(el, _, _) => (**el).clone(),
                        Type::Ptr(el, _) => (**el).clone(),
                        _ => return Err(p.err("offsetof index of non-array")),
                    };
                    let i = p.integer_expr(idx, "array element designator is not an integer constant expression")?;
                    let sz = match p.elab_sizeof(&el) {
                        Some(s) => s,
                        None => p.sizeof(&el)?,
                    };
                    Ok((o + (i.to_i128().unwrap_or(0) * sz), el))
                }
                _ => Err(p.err("unsupported offsetof designator")),
            }
        }
        let (ofs, _) = go(self, ty, desig)?;
        Ok(BigInt::from_i128(ofs))
    }

    /// The callee as Elab elaborates it: without parentheses (Cabs has
    /// none) and without `*` over a function designator (Elab.ml
    /// 2193-2197: `*f` is `f`), so that `(*printf)(...)` is the call
    /// C2C matches by name.
    fn callee_designator<'r>(&mut self, f: &'r Raw) -> &'r Raw {
        let mut f = f;
        loop {
            match f {
                Raw::Unary(op, inner) if op == "paren" => f = &**inner,
                Raw::Unary(op, inner) if op == "*" => {
                    let mut g: &Raw = &**inner;
                    while let Raw::Unary(op, i2) = g {
                        if op == "paren" || op == "*" {
                            g = &**i2;
                        } else {
                            break;
                        }
                    }
                    match g {
                        Raw::Ident(n, pos) => {
                            self.lookup_pos.set(*pos);
                            if matches!(self.lookup_var(n), Some(Type::Fun(..))) {
                                f = &**inner;
                            } else {
                                return f;
                            }
                        }
                        _ => return f,
                    }
                }
                _ => return f,
            }
        }
    }

    /// Whether C2C's rewrite by name applies to a call of identifier
    /// `name`: it does for the file-scope identifier, and for a
    /// block-scope one only if Rename leaves its name (decided after
    /// Rename: `no_rewrite_ids`, see `name_rewrite_log`).  A builtin's
    /// name is always taken (`reserve_builtins`).
    fn c2c_rewrites_name(&mut self, name: &str, pos: u32) -> bool {
        self.lookup_pos.set(pos);
        if let Ok(Some(i)) = self.ordinary_binding(name) {
            let id = self.scopes[i].get(name).and_then(|(a, _)| id_of(a));
            if let Some(id) = id {
                if self.find_global_id(name) != Some(id) {
                    if self.builtin_names.contains(name) {
                        return false;
                    }
                    let rw = !self.no_rewrite_ids.contains(&(self.id_tok[id], name.to_string()));
                    self.name_rewrite_log.push((id, name.to_string(), rw));
                    return rw;
                }
            }
        }
        true
    }

    fn elab_call(&mut self, f: &Raw, args: &[Raw]) -> Result<Expr, PErr> {
        // (Cabs has no parentheses: `(__builtin_fabs)(x)` is the same
        // call for Elab's and C2C's matches by name)
        let f0 = strip_parens_ref(f);
        let f = self.callee_designator(f);
        // Elab's own special calls match the Cabs callee (Elab.ml 1924,
        // 1952, 1962): not `(*__builtin_sel)(...)`, an ordinary call
        if let Raw::Ident(name, _) = f {
            if matches!(name.as_str(), "__builtin_sel" | "__builtin_va_start" | "__builtin_constant_p")
                && !matches!(f0, Raw::Ident(..))
            {
                return self.elab_call_plain(f, args);
            }
        }
        if let Raw::Ident(name, pos) = f {
            if matches!(
                name.as_str(),
                "__builtin_fabs"
                    | "__builtin_expect"
                    | "__builtin_va_end"
                    | "__builtin_va_copy"
                    | "__builtin_memcpy_aligned"
                    | "__builtin_annot"
                    | "__builtin_annot_intval"
                    | "__builtin_ais_annot"
                    | "__builtin_debug"
            ) && !self.c2c_rewrites_name(name, *pos)
            {
                return self.elab_call_plain(f, args);
            }
        }
        // special builtins handled by C2C
        if let Raw::Ident(name, ident_pos) = f { self.lookup_pos.set(*ident_pos);
            // C2C rewrites these calls by name (C2C.ml 906-1000), but the
            // C program still references the identifier: a file-scope
            // redeclaration of the builtin is kept by Cleanup
            if matches!(
                name.as_str(),
                "__builtin_fabs"
                    | "__builtin_expect"
                    | "__builtin_va_end"
                    | "__builtin_va_copy"
                    | "__builtin_memcpy_aligned"
                    | "__builtin_annot"
                    | "__builtin_annot_intval"
                    | "__builtin_sel"
                    | "__builtin_debug"
            ) && !self.predeclared.contains(name.as_str())
                && self.lookup_var(name).is_some()
            {
                let _ = self.lookup_actual_name(name);
            }
            match name.as_str() {
                "__builtin_offsetof" if args.len() == 2 => {
                    return match &args[0] {
                        Raw::SizeofTy(ty) => {
                            let v = self.offsetof_of(&ty.clone(), &args[1])?;
                            Ok(Expr::Val(
                                Value::Long(u_payload(&v, 64)),
                                t_long(Sign::Unsigned),
                            ))
                        }
                        _ => Err(self.err("bad __builtin_offsetof")),
                    };
                }
                // C2C.ml 971-972: `Ctyping.eunop Oabsfloat`, whose type
                // is always `double` (Ctyping.type_unop: any arithmetic
                // operand; others are a retyping error).  Elab first
                // checks the argument against the builtin's prototype
                // `double(double)`.  `__builtin_fabsf` is an ordinary
                // builtin call.
                "__builtin_fabs" if args.len() == 1 => {
                    let a = self.elab_rvalue(&args[0])?;
                    if !matches!(a.ty(), Type::Int(..) | Type::Long(..) | Type::Float(..)) {
                        return Err(self.err(
                            "passing an argument of incompatible type to parameter 1 of type 'double'",
                        ));
                    }
                    return Ok(Expr::UnOp(UnOp::AbsFloat, Box::new(a), t_double()));
                }
                // Elab (Elab.ml 1952-1960): the integer 1 if the argument
                // is a constant expression (Ceval.is_constant_expr), else
                // 0; the elaborated argument is dropped
                "__builtin_constant_p" => {
                    if args.len() != 1 {
                        return Err(self.err("'__builtin_constant_p' expects one argument"));
                    }
                    self.elab_discard(&args[0])?;
                    let v = if self.is_constant_expr(&args[0]) { 1 } else { 0 };
                    return Ok(Expr::Val(Value::Int(BigInt::from_i128(v)), t_int32()));
                }
                // C2C keeps only the first argument, but Elab elaborated
                // both: what the second references stays referenced
                // (Cleanup, Rename)
                // Elab (Elab.ml 1962-1992) types it as a conditional;
                // C2C makes it Ctyping.eselection, Csyntax's `Eselection`
                "__builtin_sel" if args.len() == 3 => {
                    let e1 = self.elab_rvalue(&args[0])?;
                    let e2 = self.elab_rvalue(&args[1])?;
                    let e3 = self.elab_rvalue(&args[2])?;
                    if !is_scalar(&e1.ty()) {
                        return Err(self.err("first argument of '__builtin_sel' is not a scalar type"));
                    }
                    let decay = |t: Type| match t {
                        Type::Array(el, _, _) => Type::Ptr(el, Attr::none()),
                        Type::Fun(..) => t_ptr(t),
                        t => t,
                    };
                    let arith = |t: &Type| matches!(t, Type::Int(..) | Type::Long(..) | Type::Float(..));
                    let (t2, t3) = (decay(e2.ty()), decay(e3.ty()));
                    if !((arith(&t2) && arith(&t3)) || (matches!(t2, Type::Ptr(..)) && matches!(t3, Type::Ptr(..)))) {
                        return Err(self.err("wrong types for the second and third arguments of '__builtin_sel'"));
                    }
                    let ty = cond_result(&e2.ty(), &e3.ty())
                        .ok_or_else(|| self.err("retyping error: __builtin_sel"))?;
                    let t = match bty_of(&ty) {
                        Bty::TInt => Xty::XInt,
                        Bty::TLong => Xty::XLong,
                        Bty::TFloat => Xty::XFloat,
                        Bty::TSingle => Xty::XSingle,
                        Bty::TAny32 => Xty::XAny32,
                        Bty::TAny64 => Xty::XAny64,
                    };
                    let sg = Signature { args: vec![Xty::XInt, t, t], res: t, cc: CallConv::default() };
                    return Ok(Expr::Builtin(
                        Box::new(ExtFun::Builtin("__builtin_sel".into(), sg)),
                        // (Ctypes.type_bool: `Tint IBool Signed`)
                        vec![Type::Int(IntSize::IBool, Sign::Signed, Attr::none()), ty.clone(), ty.clone()],
                        vec![e1, e2, e3],
                        ty,
                    ));
                }
                // C2C.ml 975: the call is its first argument, but Elab's
                // type (`etyp`, read by C2C under `sizeof`, in `_Generic`,
                // in `?:` and for the `printf` argument types) is the
                // builtin's result type `long`
                "__builtin_expect" if args.len() == 2 => {
                    let a = self.elab_rvalue(&args[0])?;
                    let a2 = self.elab_rvalue(&args[1])?;
                    // (Elab checks both arguments against the prototype
                    // `long(long, long)`: a pointer is only a warning)
                    for (k, t) in [(1, a.ty()), (2, a2.ty())] {
                        if matches!(t, Type::Struct(..) | Type::Union(..) | Type::Void(_)) {
                            return Err(self.err(format!(
                                "passing an argument of incompatible type to parameter {} of type 'long'",
                                k
                            )));
                        }
                    }
                    if self.elab_typing {
                        return Ok(Expr::Cast(Box::new(a), t_long(Sign::Signed)));
                    }
                    return Ok(a);
                }
                // C2C.ml 985-990: `EF_memcpy(size_va_list, 4)` over
                // `va_list_ptr` of both arguments (the va_list arrays
                // themselves on x86-64); Elab checks the call against
                // the builtin's prototype first
                "__builtin_va_copy" if args.len() == 2 => {
                    let call = self.elab_call_plain(f, args)?;
                    if let Expr::Call(_, es, _) = call {
                        return Ok(Expr::Builtin(
                            Box::new(ExtFun::Memcpy(BigInt::from_i128(24), BigInt::from_i128(4))),
                            vec![t_ptr(t_void()), t_ptr(t_void())],
                            es,
                            t_void(),
                        ));
                    }
                    return Err(self.err("bad __builtin_va_copy"));
                }
                "__builtin_va_end" if args.len() == 1 => {
                    let a = self.elab_rvalue(&args[0])?;
                    // Elab checks the call against the prototype
                    // `void(void *)` first (elab_arguments)
                    if !assign_compatible(&a.ty(), &t_ptr(t_void())) {
                        return Err(self.err("passing an argument of incompatible type to '__builtin_va_end'"));
                    }
                    return Ok(Expr::Cast(Box::new(a), t_void()));
                }
                "__builtin_va_arg" if args.len() == 2 => {
                    return self.elab_va_arg(&args[0], &args[1]);
                }
                // Elab.ml 1924-1935: `va_start(ap, n)`, preprocessed to
                // `__builtin_va_start(ap, n)`, is elaborated to
                // `__builtin_va_start(ap)` of type `void` (`n` is
                // elaborated and dropped); C2C.ml 974-977 passes
                // `va_list_ptr ap`, which is `ap` itself on x86-64 (the
                // va_list is not scalar)
                "__builtin_va_start" if self.lookup_var(name).is_some() => {
                    if !self.cur_vararg {
                        return Err(self.err("'va_start' used in function with fixed args"));
                    }
                    let fe = self.elab_rvalue(f)?;
                    if args.len() != 2 {
                        return Err(self.err("'__builtin_va_start' expects 2 arguments"));
                    }
                    let ap = self.elab_rvalue(&args[0])?;
                    let _ = self.elab_rvalue(&args[1])?;
                    return Ok(Expr::Call(Box::new(fe), vec![ap], t_void()));
                }
                "__builtin_memcpy_aligned" if args.len() == 4 => {
                    return self.elab_memcpy(args);
                }
                "__builtin_annot" | "__builtin_ais_annot"
                    if !args.is_empty() =>
                {
                    if name == "__builtin_ais_annot" {
                        return Err(self.err(
                            "unsupported feature: '__builtin_ais_annot' (not supported by csyntax2sexp-lgpl)",
                        ));
                    }
                    let txt = match &args[0] {
                        Raw::Str(b) => String::from_utf8_lossy(b).into_owned(),
                        _ => return Err(self.err("argument 1 of '__builtin_annot' must be a string literal")),
                    };
                    let mut tys = Vec::new();
                    let mut es = Vec::new();
                    for a in &args[1..] {
                        let e = self.elab_rvalue(a)?;
                        // C2C.convertTypAnnotArgs: unary conversion of
                        // Elab's type (decay, integer promotion)
                        let t = self.etyp(a, &e)?;
                        tys.push(unary_conversion(&t));
                        es.push(e);
                    }
                    let btys: Vec<Bty> = tys.iter().map(|t| bty_of(t)).collect();
                    let _ = btys;
                    return Ok(Expr::Builtin(
                        Box::new(ExtFun::Annot(
                            BigInt::one(),
                            txt,
                            tys.iter().map(|t| bty_of(t)).collect(),
                        )),
                        tys,
                        es,
                        t_void(),
                    ));
                }
                "__builtin_annot_intval" if args.len() == 2 => {
                    let txt = match &args[0] {
                        Raw::Str(b) => String::from_utf8_lossy(b).into_owned(),
                        _ => {
                            return Err(self.err(
                                "argument 1 of '__builtin_annot_intval' must be a string literal",
                            ))
                        }
                    };
                    let e = self.elab_rvalue(&args[1])?;
                    let ty = self.etyp(&args[1], &e)?;
                    // C2C: default_argument_conversion
                    let ty = default_argument_conversion(&ty);
                    return Ok(Expr::Builtin(
                        Box::new(ExtFun::AnnotVal(BigInt::one(), txt, bty_of(&ty))),
                        vec![ty],
                        vec![e],
                        t_int32(),
                    ));
                }
                "__builtin_debug" => {
                    return Err(self.err("too few arguments to function call, expected at least 2, have 0"));
                }
                _ => {}
            }
        }
        self.elab_call_plain(f, args)
    }

    /// An ordinary call (Elab ECALL, C2C's generic `Ecall`).
    fn elab_call_plain(&mut self, f: &Raw, args: &[Raw]) -> Result<Expr, PErr> {
        // implicit declaration of an undeclared function (C89 style,
        // Elab's "old-style usage" path): int name(), unprototyped
        // (a parenthesized callee is the same Cabs expression)
        let f = self.callee_designator(f);
        if let Raw::Ident(name, ident_pos) = f { self.lookup_pos.set(*ident_pos);
            if self.lookup_var(name).is_none()
                && self.enum_val(name).is_none()
                && !self.typedefs.contains_key(name)
            {
                if name.starts_with("__builtin_") {
                    return Err(self.err(format!("use of unknown builtin '{}'", name)));
                }
                // an enumerator of this scope declared later in the
                // expression: Elab enters the implicit declaration first,
                // then rejects the enumerator
                if self.enum_consts.last().map_or(false, |m| m.contains_key(name.as_str())) {
                    return Err(self.err(format!("'{}' redeclared as different kind of symbol", name)));
                }
                self.gensym += 1;
                let ty = Type::Fun(
                    vec![],
                    Box::new(t_int32()),
                    CallConv { vararg: None, unproto: true, structret: false },
                );
                // Elab.ml 2010-2016: `enter_or_refine_ident true` with
                // `Storage_extern`: combined with a previous declaration
                // of `top_environment`, entered in the current (block)
                // scope only
                let ty = if self.scopes.is_empty() { ty } else { self.redecl_type(name, &ty)? };
                let iid = self.global_id(name);
                if self.scopes.is_empty() {
                    self.global_types.insert(name.clone(), (ty.clone(), Storage::Extern));
                } else {
                    let sid = self.cur_scope();
                    self.local_externs.insert((sid, name.clone()));
                    self.top_extra.insert(name.clone(), (ty.clone(), Storage::Extern));
                    if let Some(sc) = self.scopes.last_mut() {
                        sc.insert(name.clone(), (id_str(iid), ty.clone()));
                    }
                }
                self.events.push(RnEvent::Decl { id: iid, sto: Storage::Extern, is_fun: true });
                if self.sizeof_depth == 0 {
                    self.mark_ref(iid);
                }
                self.cur_statics.push(Glob {
                    name: id_str(iid),
                    ty,
                    storage: Storage::Extern,
                    kind: GlobKind::FunDecl,
                    inline: false,
                    line: self.toks[self.pos.min(self.toks.len() - 1)].1,
                    readonly: false,
                });
            }
        }
        let fe = self.elab_rvalue(f)?;
        let fty = fe.ty();
        let (ret, arg_tys, cc) = match &fty {
            Type::Fun(a, r, cc) => ((**r).clone(), a.clone(), cc.clone()),
            Type::Ptr(inner, _) if matches!(&**inner, Type::Fun(..)) => match &**inner {
                Type::Fun(a, r, cc) => ((**r).clone(), a.clone(), cc.clone()),
                _ => unreachable!("guarded by the match arm"),
            },
            // rejected: by Elab for a non-function callee such as `ip()`
            // ("called object type is not a function or function
            // pointer"), by C2C's retyping for `(c ? f : 0)()`, whose
            // Ctyping type is `void *` ("retyping error: call: not a
            // function"; Elab types it as a function pointer)
            _ => {
                return Err(self.err("called object type is not a function or function pointer"))
            }
        };
        // Elab.elab_arguments: the number of arguments of a prototyped
        // call
        if !cc.unproto {
            if args.len() < arg_tys.len() {
                return Err(self.err("too few arguments to function call"));
            }
            if args.len() > arg_tys.len() && cc.vararg.is_none() {
                return Err(self.err("too many arguments to function call"));
            }
        }
        let mut es = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let e = self.elab_rvalue(a)?;
            // Elab (Elab.ml 2033-2037): without a prototype, an argument
            // of incomplete type is an error
            if cc.unproto && !matches!(e.ty(), Type::Array(..) | Type::Fun(..)) && !self.is_complete(&e.ty()) {
                return Err(self.err("argument type is incomplete"));
            }
            // Ctyping.ecall: check_arguments (check_cast to the parameter)
            if i < arg_tys.len() {
                self.need_value(&e.ty(), "illegal cast")?;
                // Elab.elab_arguments: valid_assignment or valid_cast of
                // the argument (after argument_conversion) to the
                // parameter type (otherwise only a warning)
                if self.elab_check_here(a) && !assign_compatible(&e.ty(), &arg_tys[i]) {
                    return Err(self.err("passing an argument of incompatible type"));
                }
            }
            es.push(e);
        }
        let _ = (arg_tys, cc);
        // printf under the interpreter model becomes an external builtin
        if !self.opts.native_calls {
            if let Raw::Ident(n, ident_pos) = f { self.lookup_pos.set(*ident_pos);
                if n == "printf" && self.c2c_rewrites_name(n, *ident_pos) {
                    // At C level the call is `ECall(EVar printf,...)`,
                    // so the printf declaration is referenced (Cleanup
                    // keeps it; see convert's pruning through refs);
                    // a block-scope `printf` was referenced above
                    self.lookup_pos.set(*ident_pos);
                    // (not under `sizeof`: Elab's `ESizeof` keeps only
                    // the operand's type)
                    if let (Ok(None), Some(pid)) = (self.ordinary_binding("printf"), self.find_global_id("printf")) {
                        if self.sizeof_depth == 0 {
                            self.mark_ref(pid);
                        }
                    }
                    // C2C.convertTypArgs: Elab's types of the arguments
                    let mut tys: Vec<Type> = Vec::new();
                    for (a, e) in args.iter().zip(es.iter()) {
                        tys.push(default_argument_conversion(&self.etyp(a, e)?));
                    }
                    let mut cc2 = CallConv::default();
                    cc2.vararg = Some(BigInt::one());
                    let sg = signature_of(&tys, &ret, &cc2);
                    return Ok(Expr::Builtin(
                        Box::new(ExtFun::External("printf".into(), sg)),
                        tys,
                        es,
                        ret,
                    ));
                }
            }
        }
        Ok(Expr::Call(Box::new(fe), es, ret))
    }

    fn elab_va_arg(&mut self, ap: &Raw, size_arg: &Raw) -> Result<Expr, PErr> {
        // args[1] encodes the requested type as SizeofTy(ty)
        let ty = match size_arg {
            Raw::SizeofTy(t) => t.clone(),
            _ => return Err(self.err("bad va_arg")),
        };
        let ape = self.elab_rvalue(ap)?;
        // va_list_ptr: our va_list is an array type; taking its value as in
        // C2C (Evalof) is what we have; scalar case would need Addrof.
        // C2C.make_builtin_va_arg_by_val / _by_ref (C2C.ml 367-386):
        // the helper's type has a `size_t` parameter in the by-reference
        // case
        let call_ty = |helper_ret: Type, by_ref: bool| -> Type {
            let mut ps = vec![t_ptr(t_void())];
            if by_ref {
                ps.push(t_size());
            }
            Type::Fun(ps, Box::new(helper_ret.clone()), CallConv::default())
        };
        let mk_call = |this: &mut Self, helper: &str, hret: Type, extra: Option<Expr>| -> Result<Expr, PErr> {
            let ft = call_ty(hret.clone(), extra.is_some());
            let callee = Expr::ValOf(
                Box::new(Expr::Var(helper.to_string(), ft.clone())),
                ft,
            );
            let mut cargs = vec![ape.clone()];
            if let Some(x) = extra {
                cargs.push(x);
            }
            Ok(Expr::Call(Box::new(callee), cargs, hret))
        };
        match &ty {
            Type::Int(..) => {
                let c = mk_call(self, "__compcert_va_int32", t_uint(), None)?;
                Ok(Expr::Cast(Box::new(c), ty.clone()))
            }
            Type::Ptr(..) => {
                let c = mk_call(self, "__compcert_va_int64", t_long(Sign::Unsigned), None)?;
                Ok(Expr::Cast(Box::new(c), ty.clone()))
            }
            Type::Long(..) => {
                let c = mk_call(self, "__compcert_va_int64", t_long(Sign::Unsigned), None)?;
                Ok(Expr::Cast(Box::new(c), ty.clone()))
            }
            Type::Float(..) => {
                let c = mk_call(self, "__compcert_va_float64", t_double(), None)?;
                Ok(Expr::Cast(Box::new(c), ty.clone()))
            }
            Type::Struct(..) | Type::Union(..) => {
                let sz = Expr::SizeOf(ty.clone(), t_size());
                let c = mk_call(
                    self,
                    "__compcert_va_composite",
                    t_ptr(t_void()),
                    Some(sz),
                )?;
                let cast = Expr::Cast(Box::new(c), t_ptr(ty.clone()));
                Ok(Expr::ValOf(
                    Box::new(Expr::Deref(Box::new(cast), ty.clone())),
                    ty.clone(),
                ))
            }
            _ => Err(self.err("unsupported feature: va_arg at this type")),
        }
    }

    fn elab_memcpy(&mut self, args: &[Raw]) -> Result<Expr, PErr> {
        let mut es = Vec::new();
        for a in args {
            es.push(self.elab_rvalue(a)?);
        }
        let szv = self.eval_const(&args[2])?.as_int().ok_or_else(|| {
            self.err("size argument of '__builtin_memcpy_aligned' must be a constant")
        })?;
        let alv = self.eval_const(&args[3])?.as_int().ok_or_else(|| {
            self.err("alignment argument of '__builtin_memcpy_aligned' must be a constant")
        })?;
        let dst_ty = ptr_base_type(&es[0].ty());
        let src_ty = ptr_base_type(&es[1].ty());
        Ok(Expr::Builtin(
            Box::new(ExtFun::Memcpy(szv, alv)),
            vec![dst_ty, src_ty],
            vec![es[0].clone(), es[1].clone()],
            t_void(),
        ))
    }
}

pub fn one_expr(ty: &Type) -> Expr {
    match ty {
        Type::Long(sg, _) => Expr::Val(Value::Long(BigInt::one()), Type::Long(*sg, Attr::none())),
        Type::Float(FloatSize::F64, _) => Expr::Val(Value::Float(1.0f64.to_bits()), t_double()),
        Type::Float(FloatSize::F32, _) => Expr::Val(Value::Single(1.0f32.to_bits()), t_float()),
        Type::Ptr(..) => Expr::Val(Value::Int(BigInt::one()), t_int32()),
        _ => Expr::Val(Value::Int(BigInt::one()), t_int32()),
    }
}

pub fn binop_result(op: &str, a: &Type, b: &Type) -> Type {
    match op {
        "==" | "!=" | "<" | ">" | "<=" | ">=" => t_int32(),
        "<<" | ">>" => {
            if is_ptr(a) {
                a.clone()
            } else {
                promote(a)
            }
        }
        "+" | "-" => {
            if is_ptr(a) && is_ptr(b) && op == "-" {
                t_long(Sign::Signed)
            } else if is_ptr(a) {
                ptr_base_type(a)
            } else if is_ptr(b) {
                ptr_base_type(b)
            } else {
                usual_type(a, b)
            }
        }
        _ => {
            if is_ptr(a) {
                ptr_base_type(a)
            } else {
                usual_type(a, b)
            }
        }
    }
}

/// `Ctypes.typeconv`: integer promotion of the small integer types,
/// decay of arrays and functions to pointers, removal of the top-level
/// attributes.
pub fn typeconv(t: &Type) -> Type {
    match t {
        Type::Int(IntSize::I8 | IntSize::I16 | IntSize::IBool, _, _) => t_int32(),
        Type::Array(el, _, _) => Type::Ptr(el.clone(), Attr::none()),
        Type::Fun(..) => Type::Ptr(Box::new(t.clone()), Attr::none()),
        _ => t.noattr(),
    }
}

/// `Ctyping.attr_combine`.
fn attr_combine(a1: &Attr, a2: &Attr) -> Attr {
    Attr {
        volatile: a1.volatile || a2.volatile,
        konst: a1.konst || a2.konst,
        ekind: a1.ekind,
        galign: a1.galign.max(a2.galign),
        index: false,
        ealign: a1.ealign.max(a2.ealign),
        alignas: match (&a1.alignas, &a2.alignas) {
            (None, al2) => al2.clone(),
            (al1, None) => al1.clone(),
            (Some(n1), Some(n2)) => Some(if n1 >= n2 { *n1 } else { *n2 }),
        },
    }
}

/// `Ctyping.type_combine` (`None` for its `Error`).
pub fn type_combine(t1: &Type, t2: &Type) -> Option<Type> {
    match (t1, t2) {
        (Type::Void(_), Type::Void(_)) => Some(Type::Void(VQ::default())),
        (Type::Int(s1, g1, a1), Type::Int(s2, g2, a2)) if s1 == s2 && g1 == g2 => {
            Some(Type::Int(*s1, *g1, attr_combine(a1, a2)))
        }
        (Type::Long(g1, a1), Type::Long(g2, a2)) if g1 == g2 => {
            Some(Type::Long(*g1, attr_combine(a1, a2)))
        }
        (Type::Float(s1, a1), Type::Float(s2, a2)) if s1 == s2 => {
            Some(Type::Float(*s1, attr_combine(a1, a2)))
        }
        (Type::Ptr(e1, a1), Type::Ptr(e2, a2)) => {
            Some(Type::Ptr(Box::new(type_combine(e1, e2)?), attr_combine(a1, a2)))
        }
        (Type::Array(e1, n1, a1), Type::Array(e2, n2, a2)) => {
            let e = type_combine(e1, e2)?;
            if n1 == n2 {
                Some(Type::Array(Box::new(e), n1.clone(), attr_combine(a1, a2)))
            } else {
                None
            }
        }
        (Type::Fun(args1, r1, cc1), Type::Fun(args2, r2, cc2)) => {
            let res = type_combine(r1, r2)?;
            let args = if cc1.unproto {
                args2.clone()
            } else if cc2.unproto {
                args1.clone()
            } else if args1.len() == args2.len() {
                args1
                    .iter()
                    .zip(args2.iter())
                    .map(|(x, y)| type_combine(x, y))
                    .collect::<Option<Vec<_>>>()?
            } else {
                return None;
            };
            // callconv_combine
            if cc1.vararg != cc2.vararg {
                return None;
            }
            let cc = CallConv {
                vararg: cc1.vararg.clone(),
                unproto: cc1.unproto && cc2.unproto,
                structret: cc1.structret,
            };
            Some(Type::Fun(args, Box::new(res), cc))
        }
        (Type::Struct(i1, a1), Type::Struct(i2, a2)) if i1 == i2 => {
            Some(Type::Struct(i1.clone(), attr_combine(a1, a2)))
        }
        (Type::Union(i1, a1), Type::Union(i2, a2)) if i1 == i2 => {
            Some(Type::Union(i1.clone(), attr_combine(a1, a2)))
        }
        _ => None,
    }
}

/// `Ctyping.type_conditional`, the result type of `Econdition` built by
/// `Ctyping.econdition` (C2C), over the types of the two (converted)
/// arms.  It matches on `typeconv` of the arm types, so function
/// designators and arrays decay to pointers (C11 6.3.2.1): `c ? f : g`
/// has a pointer-to-function type, like `c ? &f : &g` (issue #15).
pub fn cond_result(a: &Type, b: &Type) -> Option<Type> {
    let arith = |t: &Type| matches!(t, Type::Int(..) | Type::Long(..) | Type::Float(..));
    let is_void = |t: &Type| matches!(t, Type::Void(_));
    match (typeconv(a), typeconv(b)) {
        (ca, cb) if arith(&ca) && arith(&cb) => Some(usual_type(a, b).noattr()),
        (Type::Ptr(t1, _), Type::Ptr(t2, _)) => {
            let t = if is_void(&t1) || is_void(&t2) {
                Type::Void(VQ::default())
            } else {
                type_combine(&t1, &t2).unwrap_or(Type::Void(VQ::default()))
            };
            Some(Type::Ptr(Box::new(t), Attr::none()))
        }
        (Type::Ptr(t1, _), Type::Int(..)) => Some(Type::Ptr(t1, Attr::none())),
        (Type::Int(..), Type::Ptr(t2, _)) => Some(Type::Ptr(t2, Attr::none())),
        (t1, t2) => type_combine(&t1, &t2),
    }
}

/// `Cutil.is_literal_0` on the source expression: an integer (or
/// character) constant equal to 0, parentheses being transparent.
fn is_literal_0(r: &Raw) -> bool {
    match r {
        Raw::Int(v, _) | Raw::Char(v, _) => v.is_zero(),
        Raw::Unary(op, e) if op == "paren" => is_literal_0(e),
        _ => false,
    }
}

/// Elab's type of `c ? a : b` (Elab.ml, 6.5.15), from the source arms and
/// their Elab types: a pointer facing a literal `0` gives `TPtr(type of
/// the pointer arm)`, where Ctyping, seeing the null constant
/// `(void *) 0`, gives `void *`; in the other cases the two typings agree
/// on the types, except for the qualifiers that Ctyping drops and Elab
/// keeps: two pointers whose pointed-to types combine give a pointer
/// qualified by both arms' own qualifiers (`combine_types AttrIgnoreAll`
/// on `TPtr(ty1, a1)`, `TPtr(ty2, a2)`; `void *` and the incompatible
/// case give an unqualified `void *`), and two composites a composite
/// qualified by both; otherwise `cond_result` is used.  C2C takes
/// Elab's type in the contexts that read `etyp`: the operand of `sizeof`,
/// the argument types of the `printf` builtin and of `__builtin_annot`.
fn elab_cond_type(a: &Raw, b: &Raw, ta: &Type, tb: &Type) -> Option<Type> {
    // Elab's pointer_decay keeps a pointer's own qualifiers
    let decay = |t: &Type| match t {
        Type::Array(el, _, _) => Type::Ptr(el.clone(), Attr::none()),
        Type::Fun(..) => Type::Ptr(Box::new(t.clone()), Attr::none()),
        t => t.clone(),
    };
    match (decay(ta), decay(tb)) {
        // two pointers (Elab.ml 2313-2326): `void *` qualified by the
        // pointers' own attributes when one points to `void` or when
        // `combine_types AttrIgnoreAll` fails ("tolerance"), else the
        // combined pointer type (`int (*)[]` with `int (*)[3]` is
        // `int (*)[3]`)
        (p1 @ Type::Ptr(..), p2 @ Type::Ptr(..)) => {
            let (Type::Ptr(t1, a1), Type::Ptr(t2, a2)) = (&p1, &p2) else { unreachable!() };
            let vq = VQ { konst: a1.konst || a2.konst, volatile: a1.volatile || a2.volatile };
            let void = Type::Ptr(Box::new(Type::Void(vq)), Attr::none());
            if matches!(**t1, Type::Void(_)) || matches!(**t2, Type::Void(_)) {
                return Some(void);
            }
            Some(elab_combine(&p1, &p2).unwrap_or(void))
        }
        (Type::Ptr(t1, _), _) if is_literal_0(b) => Some(Type::Ptr(t1, Attr::none())),
        (_, Type::Ptr(t2, _)) if is_literal_0(a) => Some(Type::Ptr(t2, Attr::none())),
        _ => {
            let rt = cond_result(ta, tb)?;
            // the arms' own qualifiers after Elab's pointer_decay (which
            // gives unqualified pointers for arrays and functions)
            let own = |t: &Type| match t {
                Type::Ptr(_, at) | Type::Struct(_, at) | Type::Union(_, at) => at.volatile,
                _ => false,
            };
            let vol = own(ta) || own(tb);
            Some(match rt {
                Type::Ptr(el, _) if !matches!(*el, Type::Void(_)) && vol => {
                    Type::Ptr(el, Attr { volatile: true, ..Attr::none() })
                }
                Type::Struct(..) | Type::Union(..) if vol => {
                    let mut at = rt.attr();
                    at.volatile = true;
                    rt.with_attr(at)
                }
                rt => rt,
            })
        }
    }
}

/// Elab's `Cutil.combine_types` succeeds on `t1` and `t2` (the
/// qualifiers ignored, as with `AttrIgnoreAll`): like `type_combine`,
/// but the integer kinds that C2C merges are told apart
/// (`Attr::ekind`), an array of unknown size combines with any size, and an unprototyped function type combines with a prototype
/// whose parameter types are not changed by the default promotions
/// (`comp_conv`).
/// `Cutil.combine_types AttrIgnoreAll` (Cutil.ml 337-411): the
/// composite type, qualifiers united at every level, an array of unknown
/// size taking the other's size, an unprototyped function type the
/// other's parameters (which must survive the default promotions).
pub fn elab_combine(t1: &Type, t2: &Type) -> Option<Type> {
    let at = |a1: &Attr, a2: &Attr| Attr {
        volatile: a1.volatile || a2.volatile,
        konst: a1.konst || a2.konst,
        alignas: match (a1.alignas, a2.alignas) {
            (Some(x), Some(y)) => Some(x.max(y)),
            (x, None) => x,
            (None, y) => y,
        },
        galign: a1.galign.max(a2.galign),
        ekind: a2.ekind,
        index: false,
        ealign: a1.ealign.max(a2.ealign),
    };
    let conv_ok = |ps: &[Type]| {
        ps.iter().all(|t| {
            !matches!(t, Type::Int(IntSize::I8 | IntSize::I16 | IntSize::IBool, _, _) | Type::Float(FloatSize::F32, _))
        })
    };
    Some(match (t1, t2) {
        (Type::Void(v1), Type::Void(v2)) => {
            Type::Void(VQ { konst: v1.konst || v2.konst, volatile: v1.volatile || v2.volatile })
        }
        (Type::Int(s1, g1, a1), Type::Int(s2, g2, a2)) if s1 == s2 && g1 == g2 && a1.ekind == a2.ekind => {
            Type::Int(*s1, *g1, at(a1, a2))
        }
        (Type::Long(g1, a1), Type::Long(g2, a2)) if g1 == g2 && a1.ekind == a2.ekind => Type::Long(*g1, at(a1, a2)),
        (Type::Float(s1, a1), Type::Float(s2, a2)) if s1 == s2 && a1.ekind == a2.ekind => {
            Type::Float(*s1, at(a1, a2))
        }
        (Type::Ptr(e1, a1), Type::Ptr(e2, a2)) => Type::Ptr(Box::new(elab_combine(e1, e2)?), at(a1, a2)),
        (Type::Array(e1, n1, a1), Type::Array(e2, n2, a2)) => {
            let el = Box::new(elab_combine(e1, e2)?);
            let mut a = at(a1, a2);
            if a1.ekind {
                a.ekind = a2.ekind;
                Type::Array(el, n2.clone(), a)
            } else if a2.ekind || n1 == n2 {
                a.ekind = false;
                Type::Array(el, n1.clone(), a)
            } else {
                return None;
            }
        }
        (Type::Fun(p1, r1, c1), Type::Fun(p2, r2, c2)) => {
            let r = Box::new(elab_combine(r1, r2)?);
            match (c1.unproto, c2.unproto) {
                (true, true) => Type::Fun(vec![], r, c2.clone()),
                (true, false) => {
                    if !conv_ok(p2) {
                        return None;
                    }
                    Type::Fun(p2.clone(), r, c2.clone())
                }
                (false, true) => {
                    if !conv_ok(p1) {
                        return None;
                    }
                    Type::Fun(p1.clone(), r, c1.clone())
                }
                (false, false) => {
                    if p1.len() != p2.len() || c1.vararg.is_some() != c2.vararg.is_some() {
                        return None;
                    }
                    let ps = p1.iter().zip(p2.iter()).map(|(x, y)| elab_combine(x, y)).collect::<Option<Vec<_>>>()?;
                    Type::Fun(ps, r, c2.clone())
                }
            }
        }
        (Type::Struct(i1, a1), Type::Struct(i2, a2)) if i1 == i2 => Type::Struct(i1.clone(), at(a1, a2)),
        (Type::Union(i1, a1), Type::Union(i2, a2)) if i1 == i2 => Type::Union(i1.clone(), at(a1, a2)),
        _ => return None,
    })
}

/// `Cutil.equal_types` (Cutil.ml 413): the same type, kinds included.
pub fn elab_equal(t1: &Type, t2: &Type) -> bool {
    t1 == t2 && elab_compatible(t1, t2) && elab_compatible(t2, t1)
}

pub fn elab_compatible(t1: &Type, t2: &Type) -> bool {
    match (t1, t2) {
        (Type::Void(_), Type::Void(_)) => true,
        (Type::Int(s1, g1, a1), Type::Int(s2, g2, a2)) => s1 == s2 && g1 == g2 && a1.ekind == a2.ekind,
        (Type::Long(g1, a1), Type::Long(g2, a2)) => g1 == g2 && a1.ekind == a2.ekind,
        (Type::Float(s1, a1), Type::Float(s2, a2)) => s1 == s2 && a1.ekind == a2.ekind,
        (Type::Ptr(e1, _), Type::Ptr(e2, _)) => elab_compatible(e1, e2),
        (Type::Array(e1, n1, a1), Type::Array(e2, n2, a2)) => {
            // `comp_array_size`: an unknown size combines with any
            elab_compatible(e1, e2) && (n1 == n2 || a1.ekind || a2.ekind)
        }
        (Type::Fun(p1, r1, c1), Type::Fun(p2, r2, c2)) => {
            elab_compatible(r1, r2)
                && match (c1.unproto, c2.unproto) {
                    (true, true) => true,
                    (true, false) | (false, true) => {
                        let ps = if c1.unproto { p2 } else { p1 };
                        combine_unproto(&Type::Fun(vec![], r1.clone(), CallConv { unproto: true, ..CallConv::default() }),
                                        &Type::Fun(ps.clone(), r1.clone(), CallConv::default()))
                            .is_some()
                    }
                    (false, false) => {
                        p1.len() == p2.len()
                            && c1.vararg.is_some() == c2.vararg.is_some()
                            && p1.iter().zip(p2.iter()).all(|(x, y)| elab_compatible(x, y))
                    }
                }
        }
        (Type::Struct(i1, _), Type::Struct(i2, _)) | (Type::Union(i1, _), Type::Union(i2, _)) => i1 == i2,
        _ => false,
    }
}

/// Arithmetic types (`Cutil.is_arith_type`).
pub fn is_arith(t: &Type) -> bool {
    matches!(t, Type::Int(..) | Type::Long(..) | Type::Float(..))
}

/// `Cutil.is_scalar_type` (arrays and functions included: decay).
pub fn is_elab_scalar(t: &Type) -> bool {
    is_arith(t) || matches!(t, Type::Ptr(..) | Type::Array(..) | Type::Fun(..))
}

/// The operand checks of Elab's binary operators on the (Elab) operand
/// types: `elab_binary_arithmetic` (`*`, `/`), `elab_binary_integer` and
/// `elab_shift` (`%`, `&`, `|`, `^`, `<<`, `>>`), `BINARY(ADD/SUB)`,
/// `elab_comparison` (pointers after decay; pointer/integer mixes are
/// only warnings).
pub fn elab_binop_ok(op: &str, a: &Type, b: &Type) -> bool {
    let ptrish = |t: &Type| matches!(t, Type::Ptr(..) | Type::Array(..));
    match op {
        "*" | "/" => is_arith(a) && is_arith(b),
        "%" | "&" | "|" | "^" | "<<" | ">>" => is_integer(a) && is_integer(b),
        "+" => (is_arith(a) && is_arith(b)) || (ptrish(a) && is_integer(b)) || (is_integer(a) && ptrish(b)),
        "-" => (is_arith(a) && is_arith(b)) || (ptrish(a) && is_integer(b)) || (ptrish(a) && ptrish(b)),
        "==" | "!=" | "<" | ">" | "<=" | ">=" => {
            let p = |t: &Type| matches!(t, Type::Ptr(..) | Type::Array(..) | Type::Fun(..));
            (is_arith(a) && is_arith(b)) || (p(a) && (p(b) || is_integer(b))) || (is_integer(a) && p(b))
        }
        _ => true,
    }
}

/// `Cutil.valid_cast` (Cutil.ml 1145-1157): to `void`; from an integer,
/// pointer, array or function to an integer or pointer; between
/// arithmetic types.
pub fn cast_compatible(from: &Type, to: &Type) -> bool {
    match (from, to) {
        (_, Type::Void(_)) => true,
        (
            Type::Int(..) | Type::Long(..) | Type::Ptr(..) | Type::Array(..) | Type::Fun(..),
            Type::Int(..) | Type::Long(..) | Type::Ptr(..),
        ) => true,
        (f, t) => is_arith(f) && is_arith(t),
    }
}

/// `valid_assignment || valid_cast` (Cutil.ml 1130-1157): what Elab
/// accepts in an assignment, an initializer, an argument or a `return`
/// (with at most a warning); in addition to `valid_cast`, a composite to
/// the same composite.
pub fn assign_compatible(from: &Type, to: &Type) -> bool {
    match (from, to) {
        (Type::Struct(a, _), Type::Struct(b, _)) | (Type::Union(a, _), Type::Union(b, _)) => a == b,
        _ => cast_compatible(from, to),
    }
}

/// The decay of a function or array initializer value.
pub fn default_init_decay(t: &Type) -> Type {
    match t {
        Type::Array(el, _, _) => Type::Ptr(el.clone(), Attr::none()),
        Type::Fun(..) => t_ptr(t.clone()),
        t => t.clone(),
    }
}

/// Whether a conditional expression occurs in `r` (outside `sizeof`,
/// whose type does not depend on its operand's).
fn has_cond(r: &Raw) -> bool {
    match r {
        Raw::Tern(..) => true,
        Raw::Compound(..) => false,
        Raw::Unary(_, e) | Raw::Post(_, e) | Raw::Cast(_, e) | Raw::Member(e, _, _) => has_cond(e),
        Raw::Bin(_, a, b) | Raw::Assign(_, a, b) | Raw::Index(a, b) | Raw::Comma(a, b) => {
            has_cond(a) || has_cond(b)
        }
        // (`__builtin_expect(e, c)`: Elab's type is `long`, C2C's the
        // type of `e`)
        Raw::Call(f, args) => is_expect_callee(f) || has_cond(f) || args.iter().any(has_cond),
        _ => false,
    }
}

/// The key of an enumeration tag among the tag bindings (`tag_bind`):
/// Elab's `env_enum` is a namespace of its own, with the same scoping.
fn enum_tag_key(t: &str) -> String {
    format!("\u{1}enum {}", t)
}

/// Whether the callee `f` names `__builtin_expect`, through parentheses
/// and `*` (as `callee_designator` sees it).
fn is_expect_callee(f: &Raw) -> bool {
    match f {
        Raw::Unary(op, e) if op == "paren" || op == "*" => is_expect_callee(e),
        Raw::Ident(n, _) => n == "__builtin_expect",
        _ => false,
    }
}

// ---------- statements -------------------------------------------------

impl Parser {
    /// Elab.enter_or_refine_ident_base (Elab.ml 204-222): a block-scope
    /// declaration of a name already declared in the same scope is an
    /// error, unless both are `extern`; so is one of an enumerator of the
    /// same scope.  The outermost block of a function body shares the
    /// scope of the parameters.
    fn check_local_redef(&mut self, name: &str, is_extern: bool) -> Result<(), PErr> {
        let n = self.scopes.len();
        if n == 0 {
            return Ok(());
        }
        let sid = self.cur_scope();
        // Env.in_current_scope (Env.ml 112) compares stamps: a block
        // `extern` declaration that refers to an older file-scope
        // identifier is not of the current scope
        let start = self.scope_start.last().copied().unwrap_or(0);
        let in_cur = self.scopes[n - 1]
            .get(name)
            .map_or(false, |(a, _)| id_of(a).map_or(true, |i| i >= start));
        if in_cur && !(is_extern && self.local_externs.contains(&(sid, name.to_string()))) {
            return Err(self.err(format!("redefinition of '{}'", name)));
        }
        // (the binding is no longer the `extern` one)
        if !is_extern {
            self.local_externs.remove(&(sid, name.to_string()));
        }
        if n >= 2 && n - 2 == self.param_scope && self.scopes[n - 2].contains_key(name) {
            return Err(self.err(format!("redefinition of '{}'", name)));
        }
        if self.param_scope_clash(name) {
            return Err(self.err(format!("redefinition of '{}' as different kind of symbol", name)));
        }
        if self.enum_consts.last().map_or(false, |m| m.contains_key(name))
            || self.local_typedefs.contains(&(sid, name.to_string()))
        {
            return Err(self.err(format!("redefinition of '{}' as different kind of symbol", name)));
        }
        if is_extern {
            self.local_externs.insert((sid, name.to_string()));
        }
        Ok(())
    }

    fn declare_local(&mut self, name: &str, ty: Type) -> String {
        // A fresh Elab identity per declaration; the printed name is
        // decided later by the Rename simulation.
        let id = self.new_id(name);
        let actual = id_str(id);
        self.cur_var_ids.push(id);
        self.cur_vars.push((actual.clone(), ty.clone()));
        if let Some(sc) = self.scopes.last_mut() {
            sc.insert(name.to_string(), (actual.clone(), ty));
        }
        actual
    }

    /// `Env.new_scope` for a statement part (Elab.ml 3156-3224, 3300):
    /// tags, enumerators and declarations made in it are not visible
    /// after it.
    fn in_new_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, PErr>) -> Result<T, PErr> {
        self.scopes.push(HashMap::new());
        self.enter_scope();
        self.enum_consts.push(HashMap::new());
        let r = f(self);
        self.scopes.pop();
        self.leave_scope();
        self.enum_consts.pop();
        r
    }

    /// The bindings of the current scope before an initializer: Elab
    /// elaborates an initializer in an environment it then drops
    /// (`elab_initializer` returns no environment, Elab.ml 1755-1760), so
    /// tags, enumerators and implicit declarations made inside it are
    /// not visible after the declaration.
    fn env_mark(&self) -> EnvMark {
        EnvMark {
            tags: self.tag_bind.len(),
            enums: self.enum_consts.last().map(|m| m.keys().cloned().collect()).unwrap_or_default(),
            vars: self.scopes.last().map(|m| m.keys().cloned().collect()).unwrap_or_default(),
        }
    }

    fn env_restore(&mut self, m: EnvMark, keep: &str) {
        self.tag_bind.truncate(m.tags);
        if let Some(e) = self.enum_consts.last_mut() {
            e.retain(|k, _| m.enums.contains(k));
        }
        if let Some(sc) = self.scopes.last_mut() {
            sc.retain(|k, _| k == keep || m.vars.contains(k));
        }
    }

    pub fn parse_block(&mut self) -> Result<Stmt, PErr> {
        self.expect_punct("{")?;
        self.scopes.push(HashMap::new());
        self.enter_scope();
        self.enum_consts.push(HashMap::new());
        let mut items = Vec::new();
        while !self.at_punct("}") {
            if *self.peek() == Tok::Eof {
                return Err(self.err("unterminated block"));
            }
            if matches!(self.peek(), Tok::Pragma(_)) {
                // a pragma as a block item: ignored inside functions (Elab)
                self.pos += 1;
                continue;
            }
            if self.at_declaration_start() {
                // a declaration's initializer assignments are
                // siblings in this block's sequence (Elab)
                items.extend(self.parse_local_decl_vec()?);
            } else {
                items.push(self.parse_block_item()?);
            }
        }
        self.pos += 1;
        self.scopes.pop();
        self.leave_scope();
        self.enum_consts.pop();
        Ok(seq_of(items))
    }

    fn at_declaration_start(&self) -> bool {
        match self.peek() {
            Tok::Ident(s) => {
                matches!(
                    s.as_str(),
                    "typedef" | "extern" | "static" | "auto" | "register" | "void" | "char"
                        | "short" | "int" | "long" | "float" | "double" | "signed" | "unsigned"
                        | "_Bool" | "struct" | "union" | "enum" | "inline" | "__inline__"
                        | "__inline" | "__extension__" | "__signed__" | "_Atomic"
                        | "_Static_assert" | "_Alignas" | "__attribute__" | "__attribute" | "_Noreturn" | "__signed"
                ) || QUALIFIERS.contains(&s.as_str())
                    || (self.is_typedef_name(s)
                    && matches!(self.peek_at(1), Tok::Ident(_) | Tok::Punct("*") | Tok::Punct("(")))
            }
            _ => false,
        }
    }

    fn parse_block_item(&mut self) -> Result<Stmt, PErr> {
        if self.at_declaration_start() {
            return self.parse_local_decl_stmt();
        }
        self.parse_stmt()
    }

    fn parse_local_decl_stmt(&mut self) -> Result<Stmt, PErr> {
        Ok(seq_of(self.parse_local_decl_vec()?))
    }

    /// Elab's checks of `_Alignas` (and of the object and struct
    /// attributes of a typedef) on a declaration: Elab.enter_typedef,
    /// enter_decdef (`register`), elab_fundef and elab_definition
    /// (functions), Elab.ml 2592-2604, 2628, 2859, 2994.
    fn check_decl_alignas(&self, specs: &Specs, decl: &Decl, ty: &Type) -> Result<(), PErr> {
        let da = decl_attrs(decl);
        let std = specs.attrs.std_alignas || da.std_alignas;
        if specs.storage == Some(Storage::Typedef) {
            if std {
                return Err(self.err("alignment specified for typedef"));
            }
            if specs.attrs.packed.is_some() || da.packed.is_some() {
                return Err(self.err("attribute 'packed' not allowed in 'typedef'"));
            }
            // Elab.enter_typedef (Elab.ml 2598-2603)
            if specs.attrs.object_attr || da.object_attr {
                return Err(self.err("object attribute not allowed in 'typedef'"));
            }
        }
        if std && specs.register {
            return Err(self.err("alignment specified for 'register' object"));
        }
        if std && matches!(ty, Type::Fun(..)) {
            return Err(self.err("alignment specified for function"));
        }
        Ok(())
    }

    /// `static_assert_declaration` (Parser.vy 811, C11 6.7.10):
    /// `_Static_assert ( constant-expression , string-literal ) ;`,
    /// checked by `Elab.elab_static_assert` (Elab.ml 496).
    fn parse_static_assert(&mut self) -> Result<(), PErr> {
        self.env_dropped(|p| p.parse_static_assert_inner())
    }

    fn parse_static_assert_inner(&mut self) -> Result<(), PErr> {
        self.expect_punct("(")?;
        let e = self.parse_conditional()?;
        self.expect_punct(",")?;
        let msg = match self.next_tok() {
            Tok::Str(b) => {
                let mut b = b;
                while let Tok::Str(more) = self.peek().clone() {
                    self.pos += 1;
                    b.extend_from_slice(&more);
                }
                Some(b)
            }
            Tok::WideStr(..) => None,
            _ => return Err(self.err("syntax error: string literal expected in _Static_assert")),
        };
        self.expect_punct(")")?;
        self.expect_punct(";")?;
        let v = self.integer_expr(&e, "expression in static assertion is not an integer constant")?;
        if v.is_zero() {
            return Err(match msg {
                Some(b) => self.err(format!(
                    "static assertion failed: \"{}\"",
                    String::from_utf8_lossy(&b)
                )),
                None => self.err("static assertion failed (cannot display associated message)"),
            });
        }
        Ok(())
    }

    fn parse_local_decl_vec(&mut self) -> Result<Vec<Stmt>, PErr> {
        if self.eat_ident("_Static_assert") {
            self.parse_static_assert()?;
            return Ok(vec![]);
        }
        let snap = self.refs_snapshot();
        let specs = self.parse_specs()?;
        if specs.storage == Some(Storage::Typedef) && self.in_for_init {
            return Err(self.err("declaration of non-local variable in 'for' loop"));
        }
        if specs.storage == Some(Storage::Typedef) {
            // local typedef
            loop {
                let decl = self.parse_declarator(true, false)?;
                self.gensym += 1; // Env.enter_typedef
                let name = decl_name(&decl);
                if let Some(n) = &name {
                    self.declare_typename(n);
                }
                if name.is_none() {
                    return Err(self.err("syntax error: declarator without a name"));
                }
                let ty = self.checked_decl_type(&specs, &decl)?;
                self.check_fun_specifiers(&specs, &ty)?;
                self.check_decl_alignas(&specs, &decl, &ty)?;
                if let Some(n) = name {
                    // Elab.enter_typedef: an identifier of the same scope
                    // (`redef Env.lookup_ident`)
                    let sid = self.cur_scope();
                    // (Env.in_current_scope compares stamps: a block
                    // `extern` of an older identifier is not of this scope)
                    let start = self.scope_start.last().copied().unwrap_or(0);
                    if self
                        .scopes
                        .last()
                        .and_then(|m| m.get(&n))
                        .map_or(false, |(a, _)| id_of(a).map_or(true, |i| i >= start))
                        || self.enum_consts.last().map_or(false, |m| m.contains_key(&n))
                        || self.param_scope_clash(&n)
                    {
                        return Err(self.err(format!("redefinition of '{}' as different kind of symbol", n)));
                    }
                    // a typedef of the same scope: the same type (C11),
                    // which enters nothing (Elab.ml 2606-2616)
                    if self.local_typedefs.contains(&(sid, n.clone())) {
                        let old = self.typedefs.get(&n).cloned().unwrap_or(Type::Void(VQ::default()));
                        if !elab_equal(&old, &ty) {
                            return Err(self.err(format!("redefinition of typedef '{}' with different type", n)));
                        }
                        self.gensym -= 1;
                        if !self.eat_punct(",") {
                            break;
                        }
                        continue;
                    }
                    self.typedef_shadow.push((
                        sid,
                        n.clone(),
                        self.typedefs.get(&n).cloned(),
                        self.typedef_ids.get(&n).copied(),
                        self.typedef_enum.get(&n).copied(),
                    ));
                    self.local_typedefs.insert((sid, n.clone()));
                    let td = self.new_id(&n);
                    self.typedef_ids.insert(n.clone(), td);
                    self.events.push(RnEvent::Typedef { id: td });
                    self.note_typedef_enum(&n, &decl, &specs);
                    self.typedefs.insert(n, ty);
                }
                if !self.eat_punct(",") {
                    break;
                }
            }
            self.expect_punct(";")?;
            // (the typedef's type references its tags, `RnEvent::Typedef`)
            self.refs_restore(snap);
            return Ok(vec![]);
        }
        if self.at_punct(";") && !specs.has_type_spec {
            // (CompCert's grammar: a declaration has a type specifier)
            return Err(self.err("syntax error: a declaration without a type specifier"));
        }
        if self.eat_punct(";") {
            self.refs_restore(snap);
            return Ok(vec![]);
        }
        let base = specs.ty.clone().unwrap_or(t_int32());
        let mut items = Vec::new();
        // Elab emits a block-scope `static` or `extern` variable and a
        // block-scope function declaration as globals of their own: what
        // their specifiers and declarators reference is theirs, not the
        // function's (Cleanup drops them when unused)
        let spec_refs = self.refs_since(&snap);
        let mut any_local = false;
        loop {
            let dsnap = self.refs_snapshot();
            self.declare_before_attrs = true;
            self.kr_names = None;
            let decl = self.parse_declarator(false, false);
            self.declare_before_attrs = false;
            let decl = decl?;
            // only a function definition may have an identifier list
            // (Elab.elab_type_declarator, PROTO_OLD)
            if self.kr_names.take().is_some() {
                return Err(self.err("illegal old-style K&R function definition"));
            }
            self.gensym += 1; // Env.enter_ident (local declaration)
            let name = decl_name(&decl)
                .ok_or_else(|| self.err("expected variable name in declaration"))?;
            self.declare_varname(&name);
            let ty = self.checked_decl_type(&specs, &decl)?;
            self.check_fun_specifiers(&specs, &ty)?;
            self.check_decl_alignas(&specs, &decl, &ty)?;
            // Elab.enter_decdef (Elab.ml 2626-2690): a block-scope
            // function declaration cannot be `static`, `auto` or
            // `register`; with the default storage it keeps it and, like
            // an `extern` one, refers to the file-scope function (it is
            // emitted as a global declaration: `local && not isfun` is
            // the only local case)
            let is_fun = matches!(ty, Type::Fun(..));
            // Elab (6.8.5p3): only auto/register objects in a `for`
            if self.in_for_init
                && (is_fun || matches!(specs.storage, Some(Storage::Static) | Some(Storage::Extern)))
            {
                return Err(self.err("declaration of non-local variable in 'for' loop"));
            }
            if is_fun {
                match specs.storage {
                    Some(Storage::Static) => {
                        return Err(self.err(
                            "function declared in block scope cannot have 'static' storage class",
                        ))
                    }
                    Some(Storage::Auto) => {
                        return Err(self.err("illegal storage class on function"))
                    }
                    _ => {}
                }
            }
            // Elab.enter_decdef (Elab.ml 2630-2661)
            {
                let has_init = self.at_punct("=");
                if specs.storage == Some(Storage::Extern) && has_init {
                    return Err(self.err("'extern' declaration variable has an initializer"));
                }
                if !is_fun
                    && (matches!(ty, Type::Void(_))
                        || (has_init && !matches!(ty, Type::Array(..)) && !self.is_complete(&ty)))
                {
                    return Err(self.err(format!("variable '{}' has incomplete type", name)));
                }
            }
            let local_sto = specs.storage.unwrap_or(Storage::Default);
            if specs.storage == Some(Storage::Static)
                || specs.storage == Some(Storage::Extern)
                || is_fun
            {
                // Elab turns static (and extern) locals into globals
                // declared just before the function.  A static local
                // gets a fresh identity; an extern local refines the
                // file-scope identity.
                let ro_static = Self::decl_readonly(&ty);
                self.check_local_redef(&name, specs.storage == Some(Storage::Extern))?;
                // Elab.enter_or_refine_ident: a declaration with linkage
                // combines with the file-scope one
                // (combine_toplevel_definitions)
                let linked = specs.storage == Some(Storage::Extern) || is_fun;
                let had_global = self.global_types.contains_key(&name) || self.top_extra.contains_key(&name);
                // Elab.combine_toplevel_definitions: the storage of the
                // emitted declaration and of `top_environment`
                let old_sto = self
                    .top_sto
                    .get(&name)
                    .copied()
                    .or_else(|| self.global_types.get(&name).or_else(|| self.top_extra.get(&name)).map(|(_, s)| *s));
                let local_sto = match old_sto {
                    Some(o) if linked && !self.predeclared.contains(&name) => match (o, local_sto) {
                        (Storage::Static, _) => Storage::Static,
                        (Storage::Extern, s) => {
                            if is_fun {
                                Storage::Extern
                            } else {
                                s
                            }
                        }
                        (Storage::Default, Storage::Extern) => Storage::Extern,
                        (_, s) => s,
                    },
                    _ => local_sto,
                };
                let ty = match self
                    .top_refined
                    .get(&name)
                    .cloned()
                    .or_else(|| self.global_types.get(&name).or_else(|| self.top_extra.get(&name)).map(|(t, _)| t.clone()))
                {
                    // (the function being defined, not declared before:
                    // not in `top_environment` yet, nothing to combine)
                    Some(_) if self.cur_fundef_fresh.as_deref() == Some(name.as_str()) => ty,
                    Some(old) if linked && !self.predeclared.contains(&name) => {
                        // the refined type (combine_toplevel_definitions)
                        // is the block's binding and the emitted one
                        let comb = self.redecl_type(&name, &ty)?;
                        // `top_environment` holds the refined type and
                        // storage: later declarations combine with them
                        if self.global_types.contains_key(&name) {
                            self.top_refined.insert(name.clone(), comb.clone());
                            self.top_sto.insert(name.clone(), local_sto);
                        }
                        // (a pointer to a function too: the
                        // prototype is combined at any depth)
                        fn has_fun(t: &Type) -> bool {
                            match t {
                                Type::Fun(..) => true,
                                Type::Ptr(a, _) | Type::Array(a, _, _) => has_fun(a),
                                _ => false,
                            }
                        }
                        let _ = has_fun;
                        if matches!(ty, Type::Fun(..)) {
                            comb
                        } else {
                            match (&old, &comb) {
                                (Type::Array(_, n1, _), Type::Array(el, n2, at))
                                    if n2.is_zero() && !n1.is_zero() =>
                                {
                                    Type::Array(el.clone(), n1.clone(), at.clone()).sized()
                                }
                                _ => comb,
                            }
                        }
                    }
                    _ => ty,
                };
                if linked && !self.global_types.contains_key(&name) {
                    self.top_extra.insert(name.clone(), (ty.clone(), local_sto));
                }
                // a builtin redeclared here: a fresh identifier entered
                // in `top_environment` (Elab.emit_elab, Elab.ml 100-107);
                // the file scope still sees the builtin's binding
                if linked {
                    self.predeclared.remove(&name);
                }
                let sid = if specs.storage == Some(Storage::Extern) || is_fun {
                    self.global_id(&name)
                } else {
                    self.new_id(&name)
                };
                let senc = id_str(sid);
                // Cleanup's `visible_decl`: a default-storage
                // declaration whose type is not syntactically a function
                // (`T t;` with a function typedef) is kept even unused
                if is_fun && local_sto == Storage::Default && !decl_is_fun_syntax(&decl) && !had_global {
                    self.visible_fun_decls.insert(senc.clone());
                }
                let drefs = self.refs_since(&dsnap);
                self.refs_restore(dsnap);
                self.push_ctx(sid);
                for &i in spec_refs.iter().chain(drefs.iter()) {
                    self.mark_ref(i);
                }
                let env_mark = self.env_mark();
                let init = if self.eat_punct("=") {
                    if specs.storage == Some(Storage::Extern) {
                        return Err(self.err("extern local with initializer"));
                    }
                    Some(self.parse_initializer()?)
                } else {
                    None
                };
                let unspec = matches!(first_array_size(&decl), Some(None)) || ty.is_unsized_array();
                // the variable is in scope in its own initializer
                if let Some(sc) = self.scopes.last_mut() {
                    sc.insert(name.clone(), (senc.clone(), ty.clone()));
                }
                let (ty, init) = match init {
                    Some(ri) => {
                        let (t, i) = self.elab_initializer(&name, &ty, unspec, &ri)?;
                        // Unblock.unblock_decl: compound literals become
                        // static globals before the variable
                        let mut cls = Vec::new();
                        let i = self.cl_expand_global(&i, &mut cls)?;
                        for (cid, g) in cls {
                            self.events.push(RnEvent::Decl { id: cid, sto: Storage::Static, is_fun: false });
                            self.cur_statics.push(g);
                        }
                        // Elab: in the scope of the declaration
                        self.record_static_init(&senc, &i)?;
                        (t, Some(i))
                    }
                    None => (ty, None),
                };
                // Elab.enter_decdef (Elab.ml 2668-2672): a block-scope
                // object whose combined storage is not `extern` (`static`,
                // or an `extern` after a file-scope `static`) is complete
                if !is_fun && local_sto != Storage::Extern && !self.is_complete(&ty) {
                    return Err(self.err(format!("variable '{}' has incomplete type", name)));
                }
                self.env_restore(env_mark, &name);
                self.pop_ctx();
                if let Some(sc) = self.scopes.last_mut() {
                    sc.insert(name.clone(), (senc.clone(), ty.clone()));
                }
                self.events.push(RnEvent::Decl {
                    id: sid,
                    sto: local_sto,
                    is_fun: matches!(ty, Type::Fun(..)),
                });
                self.cur_statics.push(Glob {
                    name: senc,
                    ty: ty.clone(),
                    storage: local_sto,
                    kind: if matches!(ty, Type::Fun(..)) {
                        GlobKind::FunDecl
                    } else {
                        GlobKind::Var(init, ty.clone())
                    },
                    inline: false,
                    line: self.toks[self.pos.min(self.toks.len() - 1)].1,
                    readonly: ro_static,
                });
                if !self.eat_punct(",") {
                    break;
                }
                continue;
            }
            // Elab.enter_decdef: the variable is in scope, at its declared
            // type, in its own initializer (whose leaves Elab checks), then
            // takes the type completed by it
            any_local = true;
            self.check_local_redef(&name, false)?;
            let mut env_mark = None;
            let (ty2, initopt, actual) = if self.at_punct("=") {
                self.pos += 1;
                let actual = self.declare_local(&name, ty.clone());
                env_mark = Some(self.env_mark());
                let init = self.parse_initializer()?;
                let unspec = matches!(first_array_size(&decl), Some(None)) || ty.is_unsized_array();
                let (t, i) = self.elab_initializer(&name, &ty, unspec, &init)?;
                if let Some(v) = self.cur_vars.iter_mut().rev().find(|(n, _)| *n == actual) {
                    v.1 = t.clone();
                }
                if let Some(sc) = self.scopes.last_mut() {
                    sc.insert(name.clone(), (actual.clone(), t.clone()));
                }
                (t, Some(i), Some(actual))
            } else {
                (ty.clone(), None, None)
            };
            // Elab (Elab.ml 2667-2672): a local variable of incomplete type
            if !self.is_complete(&ty2) {
                return Err(self.err(format!("variable '{}' has incomplete type", name)));
            }
            let actual = match actual {
                Some(a) => a,
                None => self.declare_local(&name, ty2.clone()),
            };
            if specs.register {
                self.register_vars.insert(actual.clone());
            }
            if let Some(init) = initopt {
                // Unblock.process_decl: the compound literals of the
                // initializer are locals before the variable
                let at = self.cur_vars.iter().rposition(|(n, _)| *n == actual).unwrap_or(0);
                let mut order = Vec::new();
                cl_order_init(&init, &mut order);
                let sess = !order.is_empty() && self.cl_begin(order);
                // Unblock.local_initializer; the leaves were elaborated
                // by Elab with the variable at its declared type (an
                // array of unknown size, `&a` of type `(ptr (array .. 0))`)
                let base = Expr::Var(actual.clone(), ty2.clone());
                let unsized_decl = ty.is_unsized_array() || matches!(first_array_size(&decl), Some(None));
                let set_ty = |this: &mut Self, t: &Type| {
                    if let Some(sc) = this.scopes.last_mut() {
                        sc.insert(name.clone(), (actual.clone(), t.clone()));
                    }
                };
                if unsized_decl {
                    set_ty(self, &ty);
                }
                let r = self.check_local_init_size(&ty2, &init).and_then(|_| self.local_initializer(base, &init, &mut items));
                if unsized_decl {
                    set_ty(self, &ty2);
                }
                if sess {
                    self.cl_end(Some(at));
                }
                r?;
            }
            if let Some(m) = env_mark {
                self.env_restore(m, &name);
            }
            if !self.eat_punct(",") {
                break;
            }
        }
        self.expect_punct(";")?;
        if !any_local {
            if let Some(o) = snap.0 {
                if let Some(cur) = self.refs_of.get_mut(&o) {
                    for i in &spec_refs {
                        cur.remove(i);
                    }
                }
            }
        }
        Ok(items)
    }

    /// `initializer` of CompCert's parser (C99 6.7.8): an assignment
    /// expression, or a brace-enclosed list of items, each with an
    /// optional designation (`designator+ =`).  String literals are
    /// ordinary expressions here; `Elab.elab_item` recognises them.
    pub fn parse_initializer(&mut self) -> Result<RawInit, PErr> {
        if self.eat_punct("{") {
            let mut items = Vec::new();
            loop {
                // `{ }` is a syntax error; a trailing comma is allowed
                if !items.is_empty() && self.eat_punct("}") {
                    break;
                }
                let env_mark = (self.enum_log.len(), self.tag_bind.len());
                // designation: (`.` name | `[` constant `]`)+ `=`
                let mut desig: Vec<Desig> = Vec::new();
                loop {
                    if self.eat_punct(".") {
                        desig.push(Desig::Field(self.ident_name()?));
                    } else if self.eat_punct("[") {
                        // (folded by Elab in an environment it drops)
                        let v = self.env_dropped(|p| {
                            let raw = p.parse_conditional()?;
                            p.integer_expr(
                                &raw,
                                "array element designator is not an integer constant expression",
                            )
                        })?;
                        self.expect_punct("]")?;
                        desig.push(Desig::Index(v));
                    } else {
                        break;
                    }
                }
                if !desig.is_empty() {
                    self.expect_punct("=")?;
                }
                let init = self.parse_initializer()?;
                self.drop_element_env(env_mark.0, env_mark.1);
                items.push((desig, init));
                if !self.eat_punct(",") {
                    self.expect_punct("}")?;
                    break;
                }
            }
            return Ok(RawInit::List(items));
        }
        Ok(RawInit::Single(self.parse_assignment_expr()?))
    }

    pub fn parse_stmt(&mut self) -> Result<Stmt, PErr> {
        // labels: case/default handled by switch parsing; ident: label
        if self.at_punct("{") {
            return self.parse_block();
        }
        if self.eat_punct(";") {
            return Ok(Stmt::Skip);
        }
        // C99 6.8.4p3, 6.8.5p5: the controlling expression is elaborated
        // in a new scope, each sub-statement in a scope nested in it
        // (Elab.ml 3156-3185)
        if self.eat_ident("if") {
            self.expect_punct("(")?;
            return self.in_new_scope(|p| {
                let c = p.parse_expr()?;
                p.expect_punct(")")?;
                let ce = p.elab_controlling(&c)?;
                let a = p.in_new_scope(|p| p.parse_stmt())?;
                let b = if p.eat_ident("else") {
                    p.in_new_scope(|p| p.parse_stmt())?
                } else {
                    Stmt::Skip
                };
                Ok(Stmt::If(ce, Box::new(a), Box::new(b)))
            });
        }
        if self.eat_ident("while") {
            self.expect_punct("(")?;
            return self.in_new_scope(|p| {
                let c = p.parse_expr()?;
                p.expect_punct(")")?;
                let ce = p.elab_controlling(&c)?;
                let body = p.in_new_scope(|p| p.parse_loop_body())?;
                Ok(Stmt::While(ce, Box::new(body)))
            });
        }
        if self.eat_ident("do") {
            let body = self.in_new_scope(|p| p.parse_loop_body())?;
            if !self.eat_ident("while") {
                return Err(self.err("expected `while` after do body"));
            }
            self.expect_punct("(")?;
            let ce = self.in_new_scope(|p| {
                let c = p.parse_expr()?;
                p.expect_punct(")")?;
                p.expect_punct(";")?;
                p.elab_controlling(&c)
            })?;
            return Ok(Stmt::DoWhile(ce, Box::new(body)));
        }
        if self.eat_ident("for") {
            self.expect_punct("(")?;
            self.scopes.push(HashMap::new());
            self.enter_scope();
            self.enum_consts.push(HashMap::new());
            let mut decl_init = None;
            let init = if self.eat_punct(";") {
                Stmt::Skip
            } else if self.at_declaration_start() {
                let saved = std::mem::replace(&mut self.in_for_init, true);
                let s = self.parse_local_decl_vec();
                self.in_for_init = saved;
                decl_init = Some(s?);
                Stmt::Skip
            } else {
                let e = self.parse_expr()?;
                self.expect_punct(";")?;
                let (ee, _) = self.elab_full(&e)?;
                Stmt::Do(ee)
            };
            let cond = if self.eat_punct(";") {
                Expr::Val(Value::Int(BigInt::one()), t_int32())
            } else {
                let c = self.parse_expr()?;
                self.expect_punct(";")?;
                self.elab_controlling(&c)?
            };
            let inc = if self.at_punct(")") {
                Stmt::Skip
            } else {
                let e = self.parse_expr()?;
                let (ee, _) = self.elab_full(&e)?;
                Stmt::Do(ee)
            };
            self.expect_punct(")")?;
            let body = self.in_new_scope(|p| p.parse_loop_body())?;
            self.scopes.pop();
            self.leave_scope();
            self.enum_consts.pop();
            let for_stmt = Stmt::For(
                Box::new(init),
                cond,
                Box::new(inc),
                Box::new(body),
            );
            // Elab: `Sblock (decls @ [Sfor ..])`; Unblock.unblock_block
            // chains each declaration's assignments before the rest
            return Ok(match decl_init {
                Some(mut d) => {
                    d.push(for_stmt);
                    seq_of(d)
                }
                None => for_stmt,
            });
        }
        if self.eat_ident("switch") {
            self.expect_punct("(")?;
            // (Elab.ml 3219-3224: new scopes as for `while`)
            return self.in_new_scope(|p| {
                let c = p.parse_expr()?;
                p.expect_punct(")")?;
                // Ctyping.sswitch: an integer type; Elab: likewise
                let (ce, et) = p.elab_full(&c)?;
                if !is_integer(&ce.ty()) || !is_integer(&et) {
                    return Err(p.err("retyping error: wrong type for argument of switch"));
                }
                p.case_ty_stack.push(promote(&ce.ty()));
                p.switch_cases.push((HashSet::new(), false));
                let body = p.in_new_scope(|p| p.parse_switch_body_stmt());
                p.switch_cases.pop();
                p.case_ty_stack.pop();
                let body = body?;
                p.normalize_switch(ce, body)
            });
        }
        if self.eat_ident("break") {
            self.expect_punct(";")?;
            // Elab (6.8.6.3)
            if self.loop_depth == 0 && self.switch_ctx == 0 {
                return Err(self.err("'break' statement not in loop or switch statement"));
            }
            return Ok(Stmt::Break);
        }
        if self.eat_ident("continue") {
            self.expect_punct(";")?;
            // Elab (6.8.6.2)
            if self.loop_depth == 0 {
                return Err(self.err("'continue' statement not in loop statement"));
            }
            return Ok(Stmt::Continue);
        }
        if self.eat_ident("return") {
            if self.eat_punct(";") {
                return Ok(Stmt::Return(None));
            }
            let e = self.parse_expr()?;
            self.expect_punct(";")?;
            // Elab (6.8.6.4): a `void` value cannot be returned from a
            // non-void function (Elab's type)
            let (ee, et) = self.elab_full(&e)?;
            // Elab (6.8.6.4): no value in a void function; otherwise
            // valid_assignment or valid_cast to the result type
            if matches!(self.cur_ret, Type::Void(_)) {
                return Err(self.err("'return' with a value in a function returning void"));
            }
            if !assign_compatible(&et, &self.cur_ret) {
                return Err(self.err("returning a value of incompatible type"));
            }
            return Ok(Stmt::Return(Some(ee)));
        }
        if self.eat_ident("goto") {
            let l = self.ident_name()?;
            self.expect_punct(";")?;
            self.cur_gotos.push(l.clone());
            return Ok(Stmt::Goto(l));
        }
        if self.at_ident("case") {
            if self.switch_ctx == 0 {
                return Err(self.err("'case' statement not in 'switch' statement"));
            }
            self.pos += 1;
            // (what the label names is referenced: Cleanup sees Elab's
            // expression, not the folded value)
            let (v, crefs) = self.capture_refs(|p| {
                let raw = p.parse_conditional()?;
                p.expect_punct(":")?;
                p.integer_expr(&raw, "expression of 'case' label is not an integer constant")
            })?;
            if let Some(&o) = self.ctx_stack.last() {
                self.case_refs.entry(o).or_default().extend(crefs.iter().copied());
            }
            self.replay_refs(crefs);
            // case values are stored in the unsigned representation
            // of the subject's (promoted) type, like CompCert's Int
            let v = match self.case_ty_stack.last() {
                Some(Type::Long(..)) => u_payload(&v, 64),
                _ => u_payload(&v, 32),
            };
            // Elab (6.8.4.2): duplicate case values
            if let Some((seen, _)) = self.switch_cases.last_mut() {
                if !seen.insert(v.clone()) {
                    return Err(self.err("duplicate case value"));
                }
            }
            let s = self.parse_stmt()?;
            return Ok(Stmt::Case(v, Box::new(s)));
        }
        if self.at_ident("default") {
            if self.switch_ctx == 0 {
                return Err(self.err("'default' statement not in 'switch' statement"));
            }
            self.pos += 1;
            self.expect_punct(":")?;
            if let Some((_, d)) = self.switch_cases.last_mut() {
                if std::mem::replace(d, true) {
                    return Err(self.err("multiple default labels in one switch"));
                }
            }
            let s = self.parse_stmt()?;
            return Ok(Stmt::Default(Box::new(s)));
        }
        if matches!(self.peek(), Tok::Ident(k) if k == "asm" || k == "__asm" || k == "__asm__") {
            return self.parse_asm_stmt();
        }
        // label: Ident ':'
        if let (Tok::Ident(name), Tok::Punct(":")) =
            (self.peek().clone(), self.peek_at(1).clone())
        {
            if is_keyword(&name) {
                return Err(self.err(format!("syntax error before '{}'", name)));
            }
            self.pos += 2;
            // Elab: "redefinition of label"
            if !self.cur_labels.insert(name.clone()) {
                return Err(self.err(format!("redefinition of label '{}'", name)));
            }
            let s = self.parse_stmt()?;
            return Ok(Stmt::Label(name, Box::new(s)));
        }
        // expression statement
        let e = self.parse_expr()?;
        self.expect_punct(";")?;
        let (ee, _) = self.elab_full(&e)?;
        Ok(Stmt::Do(ee))
    }

    /// `asm_statement` of CompCert's parser (`asm` with `const` /
    /// `volatile` qualifiers, a template, then outputs, inputs and
    /// clobbers, each operand `[name] "constraint" (expression)`) and
    /// Elab's checks (`elab_simple_string`: narrow strings only;
    /// `elab_asm_operand`; outputs are modifiable lvalues).  The
    /// statement itself is not exported: C2C rejects a function with
    /// one if it survives Cleanup (`asm_funs`).
    fn parse_asm_stmt(&mut self) -> Result<Stmt, PErr> {
        self.pos += 1;
        while matches!(self.peek(), Tok::Ident(k) if matches!(k.as_str(),
            "const" | "__const" | "__const__" | "volatile" | "__volatile" | "__volatile__"))
        {
            self.pos += 1;
        }
        self.expect_punct("(")?;
        let simple_string = |this: &mut Self| -> Result<(), PErr> {
            match this.peek().clone() {
                Tok::Str(_) => {
                    this.pos += 1;
                    Ok(())
                }
                Tok::WideStr(..) => Err(this.err("cannot use wide string literal in 'asm'")),
                _ => Err(this.err("expected a string literal")),
            }
        };
        simple_string(self)?;
        let mut section = 0;
        while section < 3 && self.eat_punct(":") {
            section += 1;
            if section == 3 {
                // clobbers: a non-empty list of strings
                loop {
                    simple_string(self)?;
                    if !self.eat_punct(",") {
                        break;
                    }
                }
                break;
            }
            if self.at_punct(":") || self.at_punct(")") {
                continue;
            }
            loop {
                if self.eat_punct("[") {
                    match self.peek().clone() {
                        Tok::Ident(n) if !self.typedefs.contains_key(&n) => self.pos += 1,
                        _ => return Err(self.err("expected an operand name")),
                    }
                    self.expect_punct("]")?;
                }
                simple_string(self)?;
                self.expect_punct("(")?;
                let e = self.parse_expr()?;
                self.expect_punct(")")?;
                if section == 1 {
                    let le = self.elab_lvalue(&e)?;
                    self.check_modifiable(&e, &e, &le)
                        .map_err(|_| self.err("asm output is not a modifiable l-value"))?;
                } else {
                    self.elab_full(&e)?;
                }
                if !self.eat_punct(",") {
                    break;
                }
            }
        }
        self.expect_punct(")")?;
        self.expect_punct(";")?;
        self.cur_has_asm = true;
        Ok(Stmt::Skip)
    }

    /// The body of a loop (`break` / `continue` allowed).
    fn parse_loop_body(&mut self) -> Result<Stmt, PErr> {
        self.loop_depth += 1;
        let r = self.parse_stmt();
        self.loop_depth -= 1;
        r
    }

    fn parse_switch_body_stmt(&mut self) -> Result<Stmt, PErr> {
        self.switch_ctx += 1;
        let r = self.parse_stmt();
        self.switch_ctx -= 1;
        r
    }

    /// Port of SwitchNorm.normalize_switch at the Csyntax level.
    pub fn normalize_switch(&mut self, ce: Expr, body: Stmt) -> Result<Stmt, PErr> {
        // flatten
        #[derive(Clone)]
        enum Item {
            Label(Option<BigInt>),
            Stmt(Stmt),
        }
        fn flatten(s: &Stmt, out: &mut Vec<Item>) {
            match s {
                Stmt::Seq(a, b) => {
                    flatten(a, out);
                    flatten(b, out);
                }
                Stmt::Case(v, inner) => {
                    out.push(Item::Label(Some(v.clone())));
                    flatten(inner, out);
                }
                Stmt::Default(inner) => {
                    out.push(Item::Label(None));
                    flatten(inner, out);
                }
                Stmt::Label(l, inner) => {
                    out.push(Item::Stmt(Stmt::Label(l.clone(), Box::new(Stmt::Skip))));
                    flatten(inner, out);
                }
                _ => out.push(Item::Stmt(s.clone())),
            }
        }
        let mut items = Vec::new();
        flatten(&body, &mut items);
        // group: statements before the first label are the init
        let mut init: Vec<Stmt> = Vec::new();
        let mut cases: Vec<(Option<BigInt>, Vec<Stmt>)> = Vec::new();
        for it in items {
            match it {
                Item::Label(l) => cases.push((l, Vec::new())),
                Item::Stmt(s) => {
                    if let Some(last) = cases.last_mut() {
                        last.1.push(s);
                    } else {
                        init.push(s);
                    }
                }
            }
        }
        // all cases anywhere in the body (not in nested switches)
        fn all_cases(s: &Stmt, acc: &mut Vec<Option<BigInt>>) {
            match s {
                Stmt::Seq(a, b) => {
                    all_cases(a, acc);
                    all_cases(b, acc);
                }
                Stmt::If(_, a, b) => {
                    all_cases(a, acc);
                    all_cases(b, acc);
                }
                Stmt::While(_, a) | Stmt::DoWhile(_, a) => all_cases(a, acc),
                Stmt::For(a, _, b, c) => {
                    all_cases(a, acc);
                    all_cases(b, acc);
                    all_cases(c, acc);
                }
                Stmt::Case(v, inner) => {
                    acc.push(Some(v.clone()));
                    all_cases(inner, acc);
                }
                Stmt::Default(inner) => {
                    acc.push(None);
                    all_cases(inner, acc);
                }
                Stmt::Label(_, inner) => all_cases(inner, acc),
                _ => {}
            }
        }
        let mut all = Vec::new();
        all_cases(&body, &mut all);
        let init_is_skip = init.iter().all(|s| matches!(s, Stmt::Skip));
        if init_is_skip && cases.len() == all.len() {
            // structured switch
            let cs: Vec<(Option<BigInt>, Stmt)> = cases
                .into_iter()
                .map(|(l, ss)| (l, seq_of(ss)))
                .collect();
            return Ok(Stmt::Switch(ce, cs));
        }
        if !self.opts.funstructured_switch {
            return Err(self.err(
                "unsupported feature: non-structured 'switch' statement (consider adding option [-funstructured-switch])",
            ));
        }
        // unstructured: dispatch table of gotos + rewritten body
        let mut case_table: Vec<(Option<BigInt>, String)> = Vec::new();
        // (provisional names `@~N`, in creation order: numbered at the end
        // of the function in SwitchNorm's order, `renumber_switch_labels`)
        for c in &all {
            self.switch_label_counter += 1;
            case_table.push((c.clone(), format!("@~{}", self.switch_label_counter)));
        }
        self.switch_label_counter += 1;
        let end_label = format!("@~{}", self.switch_label_counter);
        self.switch_ranges.insert(self.switch_label_counter - all.len() as i64, self.switch_label_counter);
        fn subst(
            s: &Stmt,
            table: &[(Option<BigInt>, String)],
            end_label: &str,
            inloop: bool,
        ) -> Stmt {
            match s {
                Stmt::Seq(a, b) => Stmt::Seq(
                    Box::new(subst(a, table, end_label, inloop)),
                    Box::new(subst(b, table, end_label, inloop)),
                ),
                Stmt::If(e, a, b) => Stmt::If(
                    e.clone(),
                    Box::new(subst(a, table, end_label, inloop)),
                    Box::new(subst(b, table, end_label, inloop)),
                ),
                Stmt::While(e, a) => {
                    Stmt::While(e.clone(), Box::new(subst(a, table, end_label, true)))
                }
                Stmt::DoWhile(e, a) => {
                    Stmt::DoWhile(e.clone(), Box::new(subst(a, table, end_label, true)))
                }
                Stmt::For(a, e, b, c) => Stmt::For(
                    Box::new(subst(a, table, end_label, inloop)),
                    e.clone(),
                    Box::new(subst(b, table, end_label, inloop)),
                    Box::new(subst(c, table, end_label, true)),
                ),
                Stmt::Break => {
                    if inloop {
                        Stmt::Break
                    } else {
                        Stmt::Goto(end_label.to_string())
                    }
                }
                Stmt::Case(v, inner) => {
                    let lbl = table
                        .iter()
                        .find(|(c, _)| *c == Some(v.clone()))
                        .map(|(_, l)| l.clone())
                        .unwrap_or_default();
                    Stmt::Label(lbl, Box::new(subst(inner, table, end_label, inloop)))
                }
                Stmt::Default(inner) => {
                    let lbl = table
                        .iter()
                        .find(|(c, _)| c.is_none())
                        .map(|(_, l)| l.clone())
                        .unwrap_or_default();
                    Stmt::Label(lbl, Box::new(subst(inner, table, end_label, inloop)))
                }
                Stmt::Label(l, inner) => Stmt::Label(
                    l.clone(),
                    Box::new(subst(inner, table, end_label, inloop)),
                ),
                _ => s.clone(),
            }
        }
        let newbody = subst(&body, &case_table, &end_label, false);
        let mut dispatch: Vec<(Option<BigInt>, Stmt)> = Vec::new();
        let has_default = case_table.iter().any(|(c, _)| c.is_none());
        let mut table2: Vec<(Option<BigInt>, String)> = case_table.clone();
        if !has_default {
            table2.insert(0, (None, end_label.clone()));
        }
        for (c, lbl) in &table2 {
            dispatch.push((c.clone(), Stmt::Goto(lbl.clone())));
        }
        Ok(Stmt::Seq(
            Box::new(Stmt::Switch(ce, dispatch)),
            Box::new(seq(
                newbody,
                Stmt::Label(end_label, Box::new(Stmt::Skip)),
            )),
        ))
    }


    fn parse_block_item_as_switch_stmt(&mut self) -> Result<Stmt, PErr> {
        if self.at_declaration_start() {
            return self.parse_local_decl_stmt();
        }
        self.parse_stmt()
    }
}

// ---------- translation unit -------------------------------------------

pub fn first_array_size(d: &Decl) -> Option<Option<BigInt>> {
    // the first written bracket pair is the declarator node *next to*
    // the identifier (suffixes wrap around it)
    match d {
        Decl::Array(inner, n, _) => match first_array_size(inner) {
            Some(x) => Some(x),
            None => Some(n.clone()),
        },
        Decl::Ptr(i, _) | Decl::Paren(i) | Decl::Fun(i, _, _, _) | Decl::Attrs(i, _) => first_array_size(i),
        Decl::Ident(_) => None,
    }
}

fn fun_decl_parts(d: &Decl) -> Option<(Vec<(Option<String>, Type)>, bool)> {
    match d {
        // the parameters are those of the function declarator applied to
        // the identifier, the innermost one: in `int (*pick(int c))(void)`
        // they are `(int c)`
        Decl::Fun(inner, params, _, va) => {
            fun_decl_parts(inner).or_else(|| Some((params.clone(), *va)))
        }
        Decl::Ptr(i, _) | Decl::Paren(i) | Decl::Array(i, _, _) | Decl::Attrs(i, _) => fun_decl_parts(i),
        Decl::Ident(_) => None,
    }
}

impl Parser {
    pub fn parse_program(&mut self) -> Result<(), PErr> {
        while *self.peek() != Tok::Eof {
            if self.eat_punct(";") {
                continue;
            }
            // a top-level `#pragma`: Elab's Gpragma, processed by C2C
            if let Tok::Pragma(p) = self.peek().clone() {
                let line = self.toks[self.pos].1;
                let at = self.globals.len();
                self.pragmas.push((p, line, at));
                self.pos += 1;
                continue;
            }
            if self.eat_ident("_Static_assert") {
                self.parse_static_assert()?;
                continue;
            }
            let start = self.pos;
            let specs = self.parse_specs()?;
            // Elab.elab_definition / elab_fundef (Elab.ml 2815, 2971):
            // no `auto` or `register` at file scope
            if specs.storage == Some(Storage::Auto) {
                return Err(self.err("illegal storage class on file-scoped declaration"));
            }
            if self.at_punct(";") && !specs.has_type_spec {
                return Err(self.err("syntax error: a declaration without a type specifier"));
            }
            if self.eat_punct(";") {
                // a declaration without declarator (`struct S {..};`):
                // what its specifiers reference belongs to no global
                // (Cleanup keeps a composite only if a kept declaration
                // uses it); not to the next declaration
                self.pending_refs.clear();
                continue;
            }
            let base = specs.ty.clone().unwrap_or(t_int32());
            let mut first_decl = true;
            let mut was_fundef = false;
            loop {
                self.kr_names = None;
                self.last_proto_tags.clear();
                self.last_proto_enums.clear();
                let anon_mark = self.anon_stamped.len();
                self.ident_proto_tyops = None;
                self.declare_before_attrs = specs.storage != Some(Storage::Typedef);
                let decl = self.parse_declarator(true, false);
                self.declare_before_attrs = false;
                let decl = decl?;
                self.fun_proto_tags = std::mem::take(&mut self.last_proto_tags);
                self.fun_proto_enums = std::mem::take(&mut self.last_proto_enums);
                self.fun_proto_tyops = self.ident_proto_tyops.take().unwrap_or_default();
                if let Some(n) = decl_name(&decl) {
                    if specs.storage == Some(Storage::Typedef) {
                        self.declare_typename(&n);
                    } else {
                        self.declare_varname(&n);
                    }
                }

                // nothing could start a declaration here (a stray `}`,
                // `)`, `]`): the reference's parser rejects it
                if self.pos == start {
                    return Err(self.err(format!("syntax error: unexpected {:?}", self.peek())));
                }
                let name = decl_name(&decl);
                // init_declarator: a declarator has a name (Parser.vy)
                if name.is_none() {
                    return Err(self.err("syntax error: declarator without a name"));
                }
                let mut ty = self.checked_decl_type(&specs, &decl)?;
                self.check_fun_specifiers(&specs, &ty)?;
                self.check_decl_alignas(&specs, &decl, &ty)?;
                if specs.storage != Some(Storage::Typedef) {
                    if let Some(n) = &name {
                        self.shadow_predeclared(n);
                    }
                }
                let kr = self.kr_names.take();
                if kr.is_some() {
                    // only a function definition may have an identifier
                    // list (Elab.elab_type_declarator, PROTO_OLD)
                    if !first_decl || self.at_punct(";") || self.at_punct(",") || self.at_punct("=") {
                        return Err(self.err("illegal old-style K&R function definition"));
                    }
                    ty = self.kr_function_type(&ty, kr.unwrap())?;
                    // Elab.inherit_vararg: a K&R definition after a
                    // variadic prototype is variadic
                    if let (Some(n), Type::Fun(ps, r, cc)) = (&name, &ty) {
                        if matches!(self.global_types.get(n), Some((Type::Fun(_, _, oc), _)) if oc.vararg.is_some()) {
                            let cc = CallConv { vararg: Some(BigInt::from_i128(ps.len() as i128)), ..cc.clone() };
                            ty = Type::Fun(ps.clone(), r.clone(), cc);
                        }
                    }
                }
                if specs.storage == Some(Storage::Typedef) {
                    if let Some(n) = &name {
                        // Elab.enter_typedef (Elab.ml 2606-2619): a
                        // typedef of the same name has the same type
                        // and enters nothing; an identifier of the file
                        // scope is an error
                        if let Some(old) = self.typedefs.get(n) {
                            if !elab_equal(old, &ty) {
                                return Err(self.err(format!("redefinition of typedef '{}' with different type", n)));
                            }
                            self.pending_refs.clear();
                            if !self.eat_punct(",") {
                                break;
                            }
                            continue;
                        }
                        if (self.global_types.contains_key(n)
                            && (!self.predeclared.contains(n) || n.starts_with("__builtin_")))
                            || self.enum_consts.first().map_or(false, |m| m.contains_key(n))
                        {
                            return Err(self.err(format!("redefinition of '{}' as different kind of symbol", n)));
                        }
                    }
                    self.gensym += 1; // Env.enter_typedef
                    if let Some(n) = name {
                        let td = self.new_id(&n);
                        // what the specifiers referenced belongs to the
                        // typedef, not to the next declaration
                        self.flush_refs(td);
                        self.typedef_ids.insert(n.clone(), td);
                        self.events.push(RnEvent::Typedef { id: td });
                        self.note_typedef_enum(&n, &decl, &specs);
                        self.typedefs.insert(n, ty);
                    }
                    if !self.eat_punct(",") {
                        break;
                    }
                    continue;
                }
                // Elab.enter_or_refine_ident_base (Elab.ml 213-214)
                if let Some(n) = &name {
                    if self.typedefs.contains_key(n) || self.enum_consts.first().map_or(false, |m| m.contains_key(n.as_str())) {
                        return Err(self.err(format!("redefinition of '{}' as different kind of symbol", n)));
                    }
                }
                self.gensym += 1; // Env.enter_ident / elab_fundef_name
                let name = match name {
                    Some(n) => n,
                    None => {
                        // abstract declarator at top level (e.g. a lone
                        // function type): skip to ';'
                        if !self.eat_punct(",") {
                            break;
                        }
                        continue;
                    }
                };
                let gid = self.global_id(&name);
                let enc = id_str(gid);
                {
                    let mut secs = specs.attrs.sections.clone();
                    for x in decl_attrs(&decl).sections {
                        if !secs.contains(&x) {
                            secs.push(x);
                        }
                    }
                    if !secs.is_empty() {
                        let e = self.sections_of.entry(enc.clone()).or_default();
                        for x in secs {
                            if !e.contains(&x) {
                                e.push(x);
                            }
                        }
                    }
                }
                // function definition?
                if first_decl && self.at_punct("{") && matches!(ty, Type::Fun(..)) {
                    // Elab.elab_fundef (Elab.ml 2812-2813)
                    if self.builtin_names.contains(&name) {
                        return Err(self.err(format!("definition of builtin function '{}'", name)));
                    }
                    let (params, variadic) = if let Some(ps) = self.kr_params.take() {
                        // (variadic if inherited, `inherit_vararg`)
                        (ps, matches!(&ty, Type::Fun(_, _, cc) if cc.vararg.is_some()))
                    } else {
                        fun_decl_parts(&decl).ok_or_else(|| self.err("bad function declarator"))?
                    };
                    // Elab.elab_fundef (Elab.ml 2876-2877)
                    if params.iter().any(|(n, _)| n.is_none()) {
                        return Err(self.err("parameter name omitted"));
                    }
                    // Elab.elab_fundef (Elab.ml 2832-2838): a definition
                    // without a prototype gets the prototype `TFun(ty_ret,
                    // Some [], ..)` (`inherit_vararg` only matters for an
                    // earlier variadic prototype, which cannot combine)
                    let ty = match ty {
                        Type::Fun(a, r, cc) if cc.unproto => {
                            Type::Fun(a, r, CallConv { unproto: false, ..cc })
                        }
                        ty => ty,
                    };
                    let (ret, cc) = match &ty {
                        Type::Fun(_, r, cc) => ((**r).clone(), cc.clone()),
                        _ => unreachable!(),
                    };
                    // the name is visible inside its own body (in the file
                    // scope; `top_environment` gets it only after the
                    // body, Elab.emit_elab)
                    self.cur_fundef_fresh = if self.global_types.contains_key(&name)
                        || self.top_extra.contains_key(&name)
                        || self.predeclared.contains(&name)
                    {
                        None
                    } else {
                        Some(name.clone())
                    };
                    {
                        let env_ty = self.redecl_type(&name, &ty)?;
                        self.check_static_follows(&name, specs.storage.unwrap_or(Storage::Default))?;
                        let sto0 = self.refine_storage(
                            &name,
                            specs.storage.unwrap_or(Storage::Default),
                            true,
                        );
                        self.global_types.insert(name.clone(), (env_ty, sto0));
                    }
                    // a function definition: `Env.fresh_ident` of its
                    // name came before the stamps of its declarator and
                    // of its K&R parameter declarations
                    for k in anon_mark..self.anon_stamped.len() {
                        let (id, g) = self.anon_stamped[k];
                        self.anon_stamped[k].1 = g + 1;
                        self.id_base[id] = format!("_{}", g + 1);
                    }
                    let ret_enum = specs.enum_tag.is_some();
                    let data = self.parse_function(&name, params, variadic, ret.clone(), cc, ret_enum);
                    self.cur_fundef_fresh = None;
                    let data = data?;
                    let fsto = self.refine_storage(
                        &name,
                        specs.storage.unwrap_or(Storage::Default),
                        true,
                    );
                    {
                        let pids: Vec<usize> = data
                            .params
                            .iter()
                            .filter_map(|(n, _)| id_of(n))
                            .collect();
                        let lids: Vec<usize> = data
                            .vars
                            .iter()
                            .filter_map(|(n, _)| id_of(n))
                            .collect();
                        self.events.push(RnEvent::FunDef {
                            id: gid,
                            sto: fsto,
                            inline: specs.inline,
                            params: pids,
                            locals: lids,
                        });
                    }
                    // static/extern locals become globals just before
                    // the function (Elab's emitted declarations)
                    for g in std::mem::take(&mut self.cur_statics) {
                        self.globals.push(g);
                    }
                    if self.cur_has_asm {
                        self.asm_funs.insert(enc.clone());
                    }
                    self.globals.push(Glob {
                        name: enc.clone(),
                        ty,
                        storage: fsto,
                        kind: GlobKind::FunDef(data),
                        inline: specs.inline,
                        line: self.toks[self.pos.min(self.toks.len()-1)].1,
                        readonly: false,
                    });
                    self.flush_refs(gid);
                    // Elab.emit_elab (Elab.ml 105-107): after a definition,
                    // `top_environment` holds the definition's own type
                    // (`fundef_typ`), which the next declarations combine
                    // with (the file scope keeps the combined one)
                    if let Some(Glob { ty: own, .. }) = self.globals.last() {
                        let own = own.clone();
                        self.top_refined.insert(name.clone(), own);
                    }
                    self.top_sto.remove(&name);
                    first_decl = false;
                    was_fundef = true;
                    break;
                }
                let ro_before_init = Self::decl_readonly(&ty);
                // Elab.enter_decdef (Elab.ml 2630-2661)
                {
                    let sto0 = specs.storage.unwrap_or(Storage::Default);
                    let has_init = self.at_punct("=");
                    if sto0 == Storage::Extern && has_init {
                        return Err(self.err("'extern' declaration variable has an initializer"));
                    }
                    if !matches!(ty, Type::Fun(..))
                        && (matches!(ty, Type::Void(_))
                            || (has_init && !matches!(ty, Type::Array(..)) && !self.is_complete(&ty)))
                    {
                        return Err(self.err(format!("variable '{}' has incomplete type", name)));
                    }
                }
                self.push_ctx(gid);
                let env_mark = self.env_mark();
                let init = if self.eat_punct("=") {
                    Some(self.parse_initializer()?)
                } else {
                    None
                };
                self.pop_ctx();
                let sto = specs.storage.unwrap_or(Storage::Default);
                // Elab.elab_initial (Elab.ml 1720-1722)
                if matches!(ty, Type::Fun(..)) && init.is_some() {
                    return Err(self.err("illegal initializer (only variables can be initialized)"));
                }
                if matches!(ty, Type::Fun(..)) {
                    // the declaration carries the combined type (Elab
                    // emits the refined type of the identifier)
                    let ty = self.redecl_type(&name, &ty)?;
                    self.check_static_follows(&name, sto)?;
                    let sto = self.refine_storage(&name, sto, true);
                    match self.global_types.get(&name).map(|(t, _)| t.clone()) {
                        None => {
                            self.global_types.insert(name.clone(), (ty.clone(), sto));
                        }
                        Some(_) => {
                            // the environment and `top_environment` both
                            // get the combined type
                            if let Some(e) = self.global_types.get_mut(&name) {
                                e.0 = ty.clone();
                            }
                        }
                    }
                    // Cleanup.visible_decl tests the declared type
                    // syntactically: `fn_t a;` (a typedef of a function
                    // type) is `TNamed`, not `TFun`
                    let is_fun = decl_is_fun_syntax(&decl);
                    if !is_fun && sto == Storage::Default {
                        self.visible_fun_decls.insert(enc.clone());
                    }
                    self.events.push(RnEvent::Decl { id: gid, sto, is_fun });
                    self.globals.push(Glob {
                        name: enc.clone(),
                        ty,
                        storage: sto,
                        kind: GlobKind::FunDecl,
                        inline: specs.inline,
                        line: self.toks[self.pos.min(self.toks.len()-1)].1,
                        readonly: false,
                    });
                    self.flush_refs(gid);
                } else {
                    // Elab.elab_initializer: the initializer tree, and the
                    // incomplete array size completed from it (only when
                    // the declared size was unspecified, not [0])
                    // Elab.elab_decdef: the type combined with an earlier
                    // declaration (enter_or_refine_ident) before the
                    // initializer is elaborated
                    let ty = if init.is_some() && (self.global_types.contains_key(&name) || self.top_extra.contains_key(&name)) {
                        self.redecl_type(&name, &ty)?
                    } else {
                        ty
                    };
                    let unspec = ty.is_unsized_array() || (matches!(first_array_size(&decl), Some(None)) && matches!(&ty, Type::Array(_, n, _) if n.is_zero()));
                    let (ty, init) = match init {
                        Some(ri) => {
                            // the variable is in scope in its own
                            // initializer (Elab enters it first)
                            let fresh = !self.global_types.contains_key(&name);
                            if fresh {
                                self.global_types.insert(name.clone(), (ty.clone(), sto));
                            }
                            let r = self.elab_initializer(&name, &ty, unspec, &ri).and_then(|(t, i)| {
                                // Unblock.unblock_decl: compound literals
                                // become static globals before the variable
                                let mut cls = Vec::new();
                                let i = self.cl_expand_global(&i, &mut cls)?;
                                for (cid, g) in cls {
                                    self.events.push(RnEvent::Decl { id: cid, sto: Storage::Static, is_fun: false });
                                    self.globals.push(g);
                                }
                                // Elab's constant check and C2C's conversion
                                // see the variable at its refined type
                                if fresh {
                                    self.global_types.insert(name.clone(), (t.clone(), sto));
                                }
                                self.record_static_init(&enc, &i)?;
                                Ok((t, i))
                            });
                            if fresh {
                                self.global_types.remove(&name);
                            }
                            let (t, i) = r?;
                            (t, Some(i))
                        }
                        None => (ty, None),
                    };
                    self.env_restore(env_mark, &name);
                    // the combined type (Elab emits the refined type)
                    let comb = self.redecl_type(&name, &ty)?;
                    self.check_static_follows(&name, sto)?;
                    let sto = self.refine_storage(&name, sto, false);
                    // (combined with a block-scope declaration of
                    // `top_environment` too)
                    let ty = match self.global_types.get(&name) {
                        Some((old, _)) => merge_tentative_type(old, &comb),
                        None => comb,
                    };
                    self.global_types.insert(name.clone(), (ty.clone(), sto));
                    let ro = ro_before_init;
                    self.events.push(RnEvent::Decl { id: gid, sto, is_fun: false });
                    self.globals.push(Glob {
                        name: enc.clone(),
                        ty: ty.clone(),
                        storage: sto,
                        kind: GlobKind::Var(init, ty),
                        inline: specs.inline,
                        line: self.toks[self.pos.min(self.toks.len()-1)].1,
                        readonly: ro,
                    });
                    self.flush_refs(gid);
                }
                self.top_refined.remove(&name);
                self.top_sto.remove(&name);
                first_decl = false;
                if !self.eat_punct(",") {
                    break;
                }
            }
            // a declaration ends with `;` (Parser.vy `declaration`); a
            // function definition does not
            if !was_fundef {
                self.expect_punct(";")?;
            }
        }
        Ok(())
    }

    /// The parameter declarations of a K&R function definition and
    /// `Elab.elab_KR_function_parameters` (Elab.ml 2712): each parameter
    /// has its declared type (`int` by default), and the function the
    /// prototype of their promoted types (`default_argument_conversion`);
    /// a parameter whose declared type is not that (`char`, `short`,
    /// `float`) is received at the promoted type and copied to a local
    /// variable of its declared type (`extra_decls`, elab_fundef).  The
    /// definition's type (Elab.ml 2840-2846) is returned; the parameters
    /// are left in `kr_params`, the copies in `kr_extra`.
    /// The K&R parameter declarations are in the parameters' scope,
    /// which the body shares: their tags go to `parse_function`.
    fn kr_function_type(&mut self, ty: &Type, names: Vec<String>) -> Result<Type, PErr> {
        self.enter_scope();
        // (the parameters' scope: the enumerators declared there are the
        // body's too)
        self.scopes.push(HashMap::new());
        self.enum_consts.push(HashMap::new());
        let r = self.kr_function_type_inner(ty, names);
        let sid = self.cur_scope();
        let tags: Vec<(String, usize)> =
            self.tag_bind.iter().filter(|(s, _, _)| *s == sid).map(|(_, t, id)| (t.clone(), *id)).collect();
        self.fun_proto_tags.extend(tags);
        let enums = self.enum_consts.pop().unwrap_or_default();
        self.fun_proto_enums.extend(enums);
        // (pre_parser.mly: the declaration list's context lasts until the
        // end of the function)
        let m = self.tyctx_marks.last().copied().unwrap_or(0);
        let ops = self.tyctx_ops_since(m);
        self.fun_proto_tyops.extend(ops);
        self.scopes.pop();
        self.leave_scope();
        r
    }

    fn kr_function_type_inner(&mut self, ty: &Type, names: Vec<String>) -> Result<Type, PErr> {
        for (i, n) in names.iter().enumerate() {
            if names[..i].contains(n) {
                return Err(self.err(format!("redefinition of parameter '{}'", n)));
            }
        }
        let mut decls: Vec<(String, Type)> = Vec::new();
        while !self.at_punct("{") {
            if *self.peek() == Tok::Eof {
                return Err(self.err("expected function body"));
            }
            let specs = self.parse_specs()?;
            if !matches!(specs.storage, None | Some(Storage::Auto)) || specs.storage == Some(Storage::Typedef) {
                return Err(self.err("invalid storage class for function parameter"));
            }
            if self.at_punct(";") {
                return Err(self.err("declaration does not declare a parameter"));
            }
            loop {
                let decl = self.parse_declarator(false, false)?;
                let n = decl_name(&decl).ok_or_else(|| self.err("expected a parameter name"))?;
                self.declare_varname(&n);
                if !names.contains(&n) {
                    return Err(self.err(format!("declaration of '{}' which is not a function parameter", n)));
                }
                if self.at_punct("=") {
                    return Err(self.err(format!("illegal initialization of parameter '{}'", n)));
                }
                if decls.iter().any(|(m, _)| *m == n) {
                    return Err(self.err(format!("redefinition of parameter '{}'", n)));
                }
                decls.push((n, self.checked_decl_type(&specs, &decl)?));
                if !self.eat_punct(",") {
                    break;
                }
            }
            self.expect_punct(";")?;
        }
        let mut params = Vec::new();
        self.kr_extra.clear();
        for (i, n) in names.iter().enumerate() {
            let t = decls.iter().find(|(m, _)| m == n).map(|(_, t)| t.clone()).unwrap_or_else(t_int32);
            // Cutil.argument_conversion / default_argument_conversion
            let ty_var = decl_fun_arg_type(t.clone());
            let ty_param = default_argument_conversion(&ty_var);
            if ty_var.noattr() == ty_param.noattr() {
                self.gensym += 1;
                params.push((Some(n.clone()), ty_var));
            } else {
                self.gensym += 2;
                params.push((Some(n.clone()), ty_param));
                self.kr_extra.push((i, n.clone(), ty_var));
            }
        }
        let (ret, mut cc) = match ty {
            Type::Fun(_, r, cc) => ((**r).clone(), cc.clone()),
            _ => return Err(self.err("illegal old-style K&R function definition")),
        };
        cc.unproto = false;
        cc.vararg = None;
        let args = params.iter().map(|(_, t)| t.clone()).collect();
        self.kr_params = Some(params);
        Ok(Type::Fun(args, Box::new(ret), cc))
    }

    fn parse_function(
        &mut self,
        _name: &str,
        raw_params: Vec<(Option<String>, Type)>,
        _variadic: bool,
        ret: Type,
        cc: CallConv,
        ret_enum: bool,
    ) -> Result<FunData, PErr> {
        self.gensym += 1; // the __func__ declaration entered per fundef
        let fn_id = self.global_id(_name);
        self.push_ctx(fn_id);
        // Elab emits the __func__ declaration *before* the body's
        // emitted locals (static locals, implicit declarations);
        // push a placeholder kept only if the body uses it.
        let func_statics_mark = self.cur_statics.len();
        let func_id = self.new_id("__func__");
        {
            let bytes = _name.as_bytes().to_vec();
            let ty = Type::Array(
                Box::new(t_char()),
                BigInt::from_i128(bytes.len() as i128 + 1),
                Attr::none(),
            );
            let init = EInit::Array(
                bytes
                    .iter()
                    .chain(std::iter::once(&0u8))
                    .map(|c| {
                        EInit::Single(Raw::Int(
                            BigInt::from_i128(*c as i128),
                            IntSuffix { unsigned: false, long: false, llong: false, hex: false },
                        ))
                    })
                    .collect(),
            );
            self.record_static_init(&id_str(func_id), &init)?;
            self.cur_statics.push(Glob {
                name: id_str(func_id),
                ty: ty.clone(),
                storage: Storage::Static,
                kind: GlobKind::Var(Some(init), ty),
                inline: false,
                line: self.toks[self.pos.min(self.toks.len() - 1)].1,
                readonly: true,
            });
            self.events.push(RnEvent::Decl { id: func_id, sto: Storage::Static, is_fun: false });
        }
        self.cur_function = _name.to_string();
        self.cur_func_name = id_str(func_id);
        self.cur_uses_func = false;
        self.cur_has_asm = false;
        self.cur_vars = Vec::new();
        self.cur_var_ids = Vec::new();
        self.cur_ret = ret.clone();
        self.cur_vararg = _variadic;
        self.scopes.push(HashMap::new());
        let saved_param_scope = std::mem::replace(&mut self.param_scope, self.scopes.len() - 1);
        self.enter_scope();
        let sid = self.cur_scope();
        for (t, id) in std::mem::take(&mut self.fun_proto_tags) {
            self.tag_bind.push((sid, t, id));
            if let Some(d) = self.comp_def_depth.get_mut(&id_str(id)) {
                *d = sid;
            }
        }
        self.fn_param_sid = sid;
        self.fn_body_sid = 0;
        // function_definition1 (pre_parser.mly): the body is parsed in
        // the parameter list's context, then the function's name and
        // (K&R) the parameters are declared
        for (n, td) in std::mem::take(&mut self.fun_proto_tyops) {
            if td {
                self.declare_typename(&n);
            } else {
                self.declare_varname(&n);
            }
        }
        self.declare_varname(_name);
        for (pn, _) in &raw_params {
            if let Some(pn) = pn {
                self.declare_varname(pn);
            }
        }
        self.enum_consts.push(std::mem::take(&mut self.fun_proto_enums));
        let mut params = Vec::new();
        for (pname, pty) in raw_params {
            // Elab.elab_fundef (Elab.ml 2878-2879)
            if !self.is_complete(&pty) {
                return Err(self.err(format!(
                    "parameter '{}' has incomplete type",
                    pname.clone().unwrap_or_default()
                )));
            }
            let pname = pname.unwrap_or_default();
            if pname.is_empty() {
                params.push((pname, pty));
                continue;
            }
            let pid = self.new_id(&pname);
            let actual = id_str(pid);
            self.scopes
                .last_mut()
                .unwrap()
                .insert(pname, (actual.clone(), pty.clone()));
            params.push((actual, pty));
        }
        // K&R parameters received at their promoted type: a local of the
        // declared type, initialized from the parameter (Unblock)
        let mut kr_inits = Vec::new();
        for (i, n, ty_var) in std::mem::take(&mut self.kr_extra) {
            let (pact, pty) = params[i].clone();
            let var = self.declare_local(&n, ty_var.clone());
            let rhs = Expr::ValOf(Box::new(Expr::Var(pact, pty.clone())), pty);
            kr_inits.push(Stmt::Do(Expr::Assign(
                Box::new(Expr::Var(var, ty_var.clone())),
                Box::new(rhs),
                ty_var,
            )));
        }
        self.cur_labels.clear();
        self.cur_gotos.clear();
        let mut body0 = self.parse_block()?;
        // Elab (6.8.6.1): the target of a `goto` is a label of the function
        if let Some(l) = self.cur_gotos.iter().find(|l| !self.cur_labels.contains(*l)) {
            return Err(self.err(format!("use of undeclared label '{}'", l)));
        }
        // Elab.elab_fundef: `return 0` appended to `main` only when its
        // return type unrolls to `TInt(IInt, [])` (no qualifier or
        // attribute, not an enum); `sseq` keeps the body even if empty
        let main_ret = _name == "main"
            && !ret_enum
            && matches!(&ret, Type::Int(IntSize::I32, Sign::Signed, a)
                if !a.volatile && !a.konst && a.alignas.is_none() && !a.ekind);
        let kr_done = !kr_inits.is_empty();
        if kr_done {
            // Elab.elab_fundef: `Sblock (extra_decls @ [body2])`, body2
            // with main's `return 0` already appended
            if main_ret {
                body0 = Stmt::Seq(
                    Box::new(body0),
                    Box::new(Stmt::Return(Some(Expr::Val(Value::Int(BigInt::zero()), t_int32())))),
                );
            }
            kr_inits.push(body0);
            body0 = seq_of(kr_inits);
        }
        let main_ret = main_ret && !kr_done;
        self.cur_vararg = false;
        self.param_scope = saved_param_scope;
        self.fn_param_sid = 0;
        self.fn_body_sid = 0;
        self.scopes.pop();
        self.enum_consts.pop();
        if !self.cur_uses_func {
            // drop the unused __func__ placeholder
            if func_statics_mark < self.cur_statics.len() {
                self.cur_statics.remove(func_statics_mark);
            }
        }
        let vars = std::mem::take(&mut self.cur_vars);
        let mut body = body0;
        let mut vars = vars;
        let (ret2, cc2, params2) = if self.opts.fstruct_passing {
            let (r, c, p, v, b) = self.struct_pass_transform(
                ret.clone(),
                cc.clone(),
                std::mem::take(&mut params),
                vars,
                body,
            );
            vars = v;
            body = b;
            (r, c, p)
        } else {
            (ret.clone(), cc.clone(), params.clone())
        };
        if main_ret {
            body = Stmt::Seq(
                Box::new(body),
                Box::new(Stmt::Return(Some(Expr::Val(Value::Int(BigInt::zero()), t_int32())))),
            );
        }
        let _ = (params, ret.clone(), cc.clone());
        self.leave_scope();
        self.pop_ctx();
        strip_plus_stmt(&mut body);
        renumber_switch_labels(&mut body, &mut self.switch_label_final, &self.switch_ranges);
        Ok(FunData { params: params2, vars, body, ret: ret2, cc: cc2 })
    }

    // ---- global initializers (CInitData.transl_init) ----

    pub fn eval_const_with_addr(&mut self, raw: &Raw, _ty: &Type) -> Result<Const, PErr> {
        // address constants: &x, &x[i], string, x (array decay), f
        if let Raw::Ident(name, ident_pos) = raw { self.lookup_pos.set(*ident_pos);
            if let Some(t) = self.lookup_var(name) {
                if matches!(t, Type::Array(..) | Type::Fun(..)) {
                    let actual = self.lookup_actual_name(name);
                    return Ok(Const::Addr(actual, BigInt::zero()));
                }
            }
        }
        self.eval_const(raw)
    }

    pub fn const_to_init(&mut self, ty: &Type, c: Const) -> Result<InitData, PErr> {
        // conversions of the constant to the target type (CInitData)
        if matches!(ty, Type::Float(FloatSize::F64, _)) {
            return Ok(InitData::F64(match &c {
                Const::Float(f) => f.to_bits(),
                Const::Single(f) => (*f as f64).to_bits(),
                Const::Int(v) => (v.to_i128().unwrap_or(0) as f64).to_bits(),
                _ => return Err(self.err("undefined cast")),
            }));
        }
        if matches!(ty, Type::Float(FloatSize::F32, _)) {
            return Ok(InitData::F32(match &c {
                Const::Float(f) => (*f as f32).to_bits(),
                Const::Single(f) => f.to_bits(),
                Const::Int(v) => (v.to_i128().unwrap_or(0) as f32).to_bits(),
                _ => return Err(self.err("undefined cast")),
            }));
        }
        match c {
            Const::Null => Ok(InitData::I64(BigInt::zero())),
            Const::Addr(n, o) => {
                if matches!(ty, Type::Ptr(..) | Type::Fun(..)) {
                    if n.is_empty() {
                        Ok(InitData::I64(wrap_int(&o, &t_long(Sign::Signed))))
                    } else {
                        Ok(InitData::AddrOf(n, o))
                    }
                } else if matches!(ty, Type::Long(..)) && n.is_empty() {
                    Ok(InitData::I64(wrap_int(&o, &t_long(Sign::Signed))))
                } else if matches!(ty, Type::Long(..)) {
                    Ok(InitData::AddrOf(n, o))
                } else if n.is_empty() {
                    let sz = self.sizeof(ty).unwrap_or(4);
                    Ok(match sz {
                        1 => InitData::I8(wrap_int(&o, &t_int(IntSize::I8, Sign::Signed))),
                        2 => InitData::I16(wrap_int(&o, &t_int(IntSize::I16, Sign::Signed))),
                        _ => InitData::I32(wrap_int(&o, &t_int32())),
                    })
                } else {
                    Err(self.err("undefined cast"))
                }
            }
            Const::Int(v) => {
                let sz = if matches!(ty, Type::Ptr(..) | Type::Fun(..)) {
                    8
                } else {
                    self.sizeof(ty).unwrap_or(4)
                };
                // Init_intN payloads are the unsigned 32/64-bit
                // representation of the (already converted) value
                Ok(match sz {
                    1 => InitData::I8(u_payload(&wrap_int(&v, ty), 32)),
                    2 => InitData::I16(u_payload(&wrap_int(&v, ty), 32)),
                    4 => InitData::I32(u_payload(&wrap_int(&v, ty), 32)),
                    _ => InitData::I64(u_payload(&wrap_int(&v, &t_long(Sign::Signed)), 64)),
                })
            }
            Const::Float(f) => float_to_init(f, ty),
            Const::Single(f) => float_to_init(f as f64, ty),
        }
    }

}

/// The stored bytes of an integer init item (little-endian);
/// `None` for the other items (CInitData.item_byte fails on them).
pub fn item_bytes(i: &InitData) -> Option<Vec<u8>> {
    let (x, n) = match i {
        InitData::I8(x) => (x, 1),
        InitData::I16(x) => (x, 2),
        InitData::I32(x) => (x, 4),
        InitData::I64(x) => (x, 8),
        _ => return None,
    };
    let val = x.to_u128().unwrap_or(0);
    Some((0..n).map(|k| ((val >> (8 * k)) & 0xff) as u8).collect())
}

/// CInitData's failure when a bit-field carrier reads or partly
/// overwrites a pointer or floating-point item.
pub const OVERLAP_MSG: &str = "bit-field storage overlaps a pointer or floating-point initializer";

/// Write one item, splitting overlapped integer items into bytes first
/// (CInitData's byte-range writes).
/// The byte image of an object being initialized (CInitData's `IM`):
/// the items by byte offset, disjoint.
pub type Writes = std::collections::BTreeMap<i128, InitData>;

/// The largest item (8 bytes): an item overlapping `[ofs, ofs + sz)`
/// starts after `ofs - 8`.
const MAX_ITEM: i128 = 8;

pub fn write_item(writes: &mut Writes, ofs: i128, item: InitData) -> Result<(), &'static str> {
    let sz = init_size(&item);
    // the items overlapping [ofs, ofs + sz): split into bytes, those
    // outside the new item kept
    let over: Vec<i128> = writes
        .range((ofs - MAX_ITEM + 1)..(ofs + sz))
        .filter(|(o, it)| **o + init_size(it) > ofs)
        .map(|(o, _)| *o)
        .collect();
    for o in over {
        let it = writes.remove(&o).unwrap();
        // (CInitData.store: only a partly overwritten item is split)
        if o < ofs || o + init_size(&it) > ofs + sz {
            let bs = item_bytes(&it).ok_or(OVERLAP_MSG)?;
            for (k, b) in bs.iter().enumerate() {
                let at = o + k as i128;
                if at < ofs || at >= ofs + sz {
                    writes.insert(at, InitData::I8(BigInt::from_i128(*b as i128)));
                }
            }
        }
    }
    writes.insert(ofs, item);
    Ok(())
}

pub fn read_carrier(writes: &Writes, ofs: i128, unit: i128) -> Result<BigInt, &'static str> {
    let mut bytes = vec![0u8; unit.max(0) as usize];
    for (o, it) in writes.range((ofs - MAX_ITEM + 1)..(ofs + unit)) {
        if *o + init_size(it) <= ofs {
            continue;
        }
        let bs = item_bytes(it).ok_or(OVERLAP_MSG)?;
        for (k, b) in bs.iter().enumerate() {
            let at = o + k as i128 - ofs;
            if at >= 0 && (at as usize) < bytes.len() {
                bytes[at as usize] = *b;
            }
        }
    }
    let mut v = BigInt::zero();
    for (k, b) in bytes.iter().enumerate() {
        v = v.add(&BigInt::from_i128(*b as i128).shl((8 * k) as u32));
    }
    Ok(v)
}

/// The items in order, maximal gaps merged into one Init_space run each.
pub fn finalize_init(total: i128, writes: &Writes) -> Vec<InitData> {
    let mut out = Vec::new();
    let mut cur = 0i128;
    for (o, it) in writes {
        if *o > cur {
            out.push(InitData::Space(BigInt::from_i128(o - cur)));
        }
        out.push(it.clone());
        cur = cur.max(o + init_size(it));
    }
    if total > cur {
        out.push(InitData::Space(BigInt::from_i128(total - cur)));
    }
    out
}

/// `v mod 2^bits`, non-negative.
pub fn u_payload(v: &BigInt, bits: u32) -> BigInt {
    let m = BigInt::one().shl(bits);
    let (_, mut r) = v.divmod_trunc(&m);
    if r.signum() < 0 {
        r = r.add(&m);
    }
    r
}

pub fn push_bf_unit(usz: IntSize, _sg: Sign, unit: i128, packed: &BigInt, out: &mut Vec<InitData>) {
    let _ = usz;
    out.push(match unit {
        1 => InitData::I8(u_payload(packed, 8)),
        2 => InitData::I16(u_payload(packed, 16)),
        _ => InitData::I32(u_payload(packed, 32)),
    });
}

pub fn init_size(i: &InitData) -> i128 {
    match i {
        InitData::I8(_) => 1,
        InitData::I16(_) => 2,
        InitData::I32(_) | InitData::F32(_) => 4,
        InitData::I64(_) | InitData::F64(_) | InitData::AddrOf(..) => 8,
        InitData::Space(n) => n.to_i128().unwrap_or(0),
    }
}

// ---------- StructPassing (cparser/StructPassing.ml, SR_ref mode) -----

pub fn composite_ret(ty: &Type) -> Option<Type> {
    match ty {
        Type::Fun(_, r, _) => match &**r {
            Type::Struct(..) | Type::Union(..) => Some((**r).clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `StructPassing.transf_type` (StructPassing.ml 212-244) under the
/// interpreter's conventions (`SR_ref`, `SP_ref_callee`): a function type
/// returning a composite returns `void`, takes the destination pointer
/// as first parameter (not when it is unprototyped) and gets the
/// `structreturn` attribute; the rewriting goes through function
/// parameters and results, pointers and arrays (not composites: their
/// members are rewritten by `transf_composite`).
pub fn structret_type(ty: &Type) -> Type {
    match ty {
        Type::Fun(args, r, cc) => {
            let args2: Vec<Type> = args.iter().map(structret_type).collect();
            let r2 = structret_type(r);
            match &**r {
                Type::Struct(..) | Type::Union(..) => {
                    let mut a = Vec::new();
                    if !cc.unproto {
                        a.push(Type::Ptr(Box::new(r2), Attr::none()));
                        a.extend(args2);
                    }
                    // C2C.convertCallconv counts the fixed parameters
                    // of the rewritten type, the destination included
                    let vararg = cc.vararg.as_ref().map(|_| BigInt::from_i128(a.len() as i128));
                    Type::Fun(a, Box::new(Type::Void(VQ::default())), CallConv { structret: true, vararg, ..cc.clone() })
                }
                _ => Type::Fun(args2, Box::new(r2), cc.clone()),
            }
        }
        Type::Ptr(inner, at) => Type::Ptr(Box::new(structret_type(inner)), at.clone()),
        Type::Array(el, n, at) => Type::Array(Box::new(structret_type(el)), n.clone(), at.clone()),
        _ => ty.clone(),
    }
}

/// StructPassing rewrites the type of every expression
/// (`transf_expr`: `newty = transf_type env e.etyp`, and the types of
/// casts, `sizeof`, `alignof`; StructPassing.ml 264-297).  Applied after
/// the call rewriting (which needs the original types).
pub fn structret_expr_types(e: &mut Expr) {
    let x = |t: &mut Type| *t = structret_type(t);
    match e {
        Expr::Plus(a) => structret_expr_types(a),
        Expr::Val(_, t) | Expr::Var(_, t) | Expr::Loc(_, _, _, t) => x(t),
        Expr::Field(a, _, t)
        | Expr::ValOf(a, t)
        | Expr::Deref(a, t)
        | Expr::AddrOf(a, t)
        | Expr::UnOp(_, a, t)
        | Expr::Cast(a, t)
        | Expr::PostIncr(_, a, t) => {
            structret_expr_types(a);
            x(t)
        }
        Expr::BinOp(_, a, b, t)
        | Expr::SeqAnd(a, b, t)
        | Expr::SeqOr(a, b, t)
        | Expr::Assign(a, b, t)
        | Expr::Comma(a, b, t) => {
            structret_expr_types(a);
            structret_expr_types(b);
            x(t)
        }
        Expr::AssignOp(_, a, b, t1, t2) => {
            structret_expr_types(a);
            structret_expr_types(b);
            x(t1);
            x(t2)
        }
        Expr::Cond(a, b, c, t) => {
            structret_expr_types(a);
            structret_expr_types(b);
            structret_expr_types(c);
            x(t)
        }
        Expr::SizeOf(t1, t2) | Expr::AlignOf(t1, t2) => {
            x(t1);
            x(t2)
        }
        Expr::Call(f, args, t) => {
            structret_expr_types(f);
            args.iter_mut().for_each(structret_expr_types);
            x(t)
        }
        Expr::Builtin(_, tys, args, t) => {
            tys.iter_mut().for_each(x);
            args.iter_mut().for_each(structret_expr_types);
            x(t)
        }
        Expr::Paren(a, t1, t2) => {
            structret_expr_types(a);
            x(t1);
            x(t2)
        }
    }
}

/// `structret_expr_types` over the expressions of a statement.
pub fn structret_stmt_types(s: &mut Stmt) {
    match s {
        Stmt::Do(e) | Stmt::Return(Some(e)) => structret_expr_types(e),
        Stmt::Seq(a, b) => {
            structret_stmt_types(a);
            structret_stmt_types(b);
        }
        Stmt::If(e, a, b) => {
            structret_expr_types(e);
            structret_stmt_types(a);
            structret_stmt_types(b);
        }
        Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
            structret_expr_types(e);
            structret_stmt_types(a);
        }
        Stmt::For(a, e, b, c) => {
            structret_stmt_types(a);
            structret_expr_types(e);
            structret_stmt_types(b);
            structret_stmt_types(c);
        }
        Stmt::Switch(e, cs) => {
            structret_expr_types(e);
            cs.iter_mut().for_each(|(_, x)| structret_stmt_types(x));
        }
        Stmt::Label(_, x) | Stmt::Case(_, x) | Stmt::Default(x) => structret_stmt_types(x),
        _ => {}
    }
}

pub struct StructPassing {
    pub temps: Vec<(String, Type)>, // occurrence order
    pub own_res: Option<Type>,      // composite type *this* function returns
}

impl StructPassing {
    pub fn new(own_ret: &Type) -> Self {
        let own_res = match own_ret {
            Type::Struct(..) | Type::Union(..) => Some(own_ret.clone()),
            _ => None,
        };
        StructPassing { temps: Vec::new(), own_res }
    }

    fn fresh_tmp(&mut self, ty: &Type) -> String {
        let name = format!("\u{2}tmp{}", self.temps.len());
        self.temps.push((name.clone(), ty.clone()));
        name
    }

    fn callee_composite(ty: &Type) -> Option<Type> {
        match ty {
            Type::Fun(args, r, cc) => {
                let _ = (args, cc);
                match &**r {
                    Type::Struct(..) | Type::Union(..) => Some((**r).clone()),
                    _ => None,
                }
            }
            Type::Ptr(inner, _) => Self::callee_composite(inner),
            _ => None,
        }
    }

    fn xform_type(t: &Type) -> Type {
        structret_type(t)
    }

    pub fn expr(&mut self, e: Expr, effects: bool, outer: bool) -> Expr {
        // `effects` = statement position; `outer` = top of a Do/assign
        match e {
            Expr::Assign(l, r, ty) => {
                // EBinop(Oassign, lhs, ECall) goes through transf_call
                if let Expr::Call(..) = *r {
                    return self.assign_call(*l, *r, &ty);
                }
                if Self::is_composite_printf(&r) {
                    let lty = l.ty();
                    let (call, tmp_var, sty) = self.printf_sret(*r);
                    // (as `call_assign`)
                    let assign = Expr::Assign(
                        Box::new(*l),
                        Box::new(Expr::ValOf(Box::new(tmp_var), sty)),
                        lty.clone(),
                    );
                    return Expr::Comma(Box::new(call), Box::new(assign), lty);
                }
                // (OCaml evaluates constructor arguments right to left:
                // temporaries are created in that order, and
                // `Transform.get_temps` lists them in creation order)
                let r2 = self.expr(*r, false, false);
                let l2 = self.expr(*l, false, false);
                Expr::Assign(Box::new(l2), Box::new(r2), ty)
            }
            Expr::Call(f, args, ty) => self.call(*f, args, &ty, effects, None),
            Expr::Comma(a, b, _) => {
                // StructPassing.transf_expr rebuilds `,` with
                // `Cutil.ecomma` (re-associated to the left)
                let b2 = self.expr(*b, effects, false);
                let a2 = self.expr(*a, true, false);
                crate::init::ecomma(a2, b2)
            }
            Expr::Cond(c, a, b, ty) => {
                let b2 = self.expr(*b, effects, false);
                let a2 = self.expr(*a, effects, false);
                let c2 = self.expr(*c, false, false);
                Expr::Cond(Box::new(c2), Box::new(a2), Box::new(b2), ty)
            }
            Expr::BinOp(o, x, y, ty) => {
                let y2 = self.expr(*y, false, false);
                let x2 = self.expr(*x, false, false);
                Expr::BinOp(o, Box::new(x2), Box::new(y2), ty)
            }
            Expr::SeqAnd(x, y, ty) => {
                let y2 = self.expr(*y, false, false);
                let x2 = self.expr(*x, false, false);
                Expr::SeqAnd(Box::new(x2), Box::new(y2), ty)
            }
            Expr::SeqOr(x, y, ty) => {
                let y2 = self.expr(*y, false, false);
                let x2 = self.expr(*x, false, false);
                Expr::SeqOr(Box::new(x2), Box::new(y2), ty)
            }
            Expr::AssignOp(o, l, r, tres, ty) => {
                let r2 = self.expr(*r, false, false);
                let l2 = self.expr(*l, false, false);
                Expr::AssignOp(o, Box::new(l2), Box::new(r2), tres, ty)
            }
            Expr::Cast(x, t) => {
                let t2 = Self::xform_type(&t);
                let x2 = self.expr(*x, false, false);
                Expr::Cast(Box::new(x2), t2)
            }
            Expr::Field(x, m, ty) => {
                let x2 = self.expr(*x, false, false);
                Expr::Field(Box::new(x2), m, ty)
            }
            Expr::ValOf(x, ty) => {
                let x2 = self.expr(*x, false, false);
                Expr::ValOf(Box::new(x2), ty)
            }
            Expr::Deref(x, ty) => {
                let x2 = self.expr(*x, false, false);
                Expr::Deref(Box::new(x2), ty)
            }
            Expr::AddrOf(x, ty) => {
                let x2 = self.expr(*x, false, false);
                Expr::AddrOf(Box::new(x2), ty)
            }
            Expr::UnOp(o, x, ty) => {
                let x2 = self.expr(*x, false, false);
                Expr::UnOp(o, Box::new(x2), ty)
            }
            Expr::PostIncr(i, x, ty) => {
                let x2 = self.expr(*x, false, false);
                Expr::PostIncr(i, Box::new(x2), ty)
            }
            e @ Expr::Builtin(..) if Self::is_composite_printf(&e) => {
                let (call, tmp_var, sty) = self.printf_sret(e);
                if effects {
                    call
                } else {
                    Expr::Comma(Box::new(call), Box::new(Expr::ValOf(Box::new(tmp_var), sty.clone())), sty)
                }
            }
            Expr::Builtin(ef, tys, args, ty) => {
                // transf_call: `List.map` (left to right) for the
                // annotations, `transf_arguments` (right to left) else
                let fwd = matches!(*ef, ExtFun::Annot(..) | ExtFun::AnnotVal(..));
                let args2 = self.args_in_order(args, fwd);
                let tys2: Vec<Type> = tys.iter().map(Self::xform_type).collect();
                Expr::Builtin(ef, tys2, args2, ty)
            }
            Expr::SizeOf(t, ty) => Expr::SizeOf(Self::xform_type(&t), ty),
            Expr::AlignOf(t, ty) => Expr::AlignOf(Self::xform_type(&t), ty),
            Expr::Paren(x, tc, ty) => {
                let x2 = self.expr(*x, effects, outer);
                Expr::Paren(Box::new(x2), tc, ty)
            }
            Expr::Plus(x) => Expr::Plus(Box::new(self.expr(*x, false, false))),
            other => other,
        }
    }

    /// A call of a callee named `printf` (a local or a parameter) whose
    /// type returns a composite, rewritten by C2C to the `printf`
    /// builtin: StructPassing ran before, on the C call.
    fn is_composite_printf(e: &Expr) -> bool {
        matches!(e, Expr::Builtin(ef, _, _, Type::Struct(..) | Type::Union(..))
            if matches!(&**ef, ExtFun::External(n, _) if n == "printf"))
    }

    /// StructPassing's `transf_call` of such a call (the hidden result
    /// pointer first, the call of type `void`), then C2C's builtin over
    /// the transformed arguments: the call, the temporary, its type.
    fn printf_sret(&mut self, e: Expr) -> (Expr, Expr, Type) {
        let (tys, args, sty) = match e {
            Expr::Builtin(_, tys, args, ty) => (tys, args, ty),
            _ => unreachable!(),
        };
        let args2 = self.args_in_order(args, false);
        let tmp = self.fresh_tmp(&sty);
        let tmp_var = Expr::Var(tmp, sty.clone());
        let pty = Type::Ptr(Box::new(sty.clone()), Attr::none());
        let mut cargs = vec![Expr::AddrOf(Box::new(tmp_var.clone()), pty.clone())];
        cargs.extend(args2);
        let mut tys2 = vec![pty];
        tys2.extend(tys.iter().map(Self::xform_type));
        let mut cc = CallConv::default();
        cc.vararg = Some(BigInt::one());
        let void = Type::Void(VQ::default());
        let sg = signature_of(&tys2, &void, &cc);
        let call = Expr::Builtin(Box::new(ExtFun::External("printf".into(), sg)), tys2, cargs, void);
        (call, tmp_var, sty)
    }

    fn assign_call(&mut self, l: Expr, call: Expr, _ty: &Type) -> Expr {
        let (f, args, cty) = match call {
            Expr::Call(f, a, t) => (f, a, t),
            _ => unreachable!(),
        };
        match Self::callee_composite(&f.ty()) {
            None => {
                // `transf_call env ctx (Some (transf_expr env Val lhs))`:
                // the target, the callee, then the arguments
                let l2 = self.expr(l, false, false);
                let f2 = self.expr(*f, false, false);
                let args2 = self.args_in_order(args, false);
                Expr::Assign(
                    Box::new(l2),
                    Box::new(Expr::Call(Box::new(f2), args2, cty.clone())),
                    _ty.clone(),
                )
            }
            Some(sty) => {
                let lhs_ty = l.ty();
                let _ = lhs_ty;
                self.call_assign(l, *f, args, sty)
            }
        }
    }

    fn call_assign(&mut self, l: Expr, f: Expr, args: Vec<Expr>, sty: Type) -> Expr {
        let fty = f.ty();
        let _ = fty;
        let f2 = self.callee_expr(f);
        let args2 = self.args_in_order(args, false);
        let tmp = self.fresh_tmp(&sty);
        let tmp_var = Expr::Var(tmp.clone(), sty.clone());
        let mut cargs = vec![Expr::AddrOf(
            Box::new(tmp_var.clone()),
            Type::Ptr(Box::new(sty.clone()), Attr::none()),
        )];
        cargs.extend(args2);
        let new_fn_ty = structret_type(&cty_of(&f2));
        let _ = new_fn_ty;
        let call = Expr::Call(Box::new(f2), cargs, Type::Void(VQ::default()));
        // Cutil.eassign: the assignment (and so the comma) has the type
        // of the destination, qualifiers included (Ctyping.eassign)
        let lty = l.ty();
        let assign = Expr::Assign(
            Box::new(l),
            Box::new(Expr::ValOf(Box::new(tmp_var), sty.clone())),
            lty.clone(),
        );
        Expr::Comma(Box::new(call), Box::new(assign), lty)
    }

    fn callee_expr(&mut self, f: Expr) -> Expr {
        // transform the callee's *type* to the struct-return form
        let e = self.expr(f, false, false);
        fn fix_type(e: Expr) -> Expr {
            // rewrite the function type along the callee spine
            // (var / evalof / deref / field)
            match e {
                Expr::Var(n, t) => Expr::Var(n, structret_type(&t)),
                Expr::ValOf(x, t) => {
                    Expr::ValOf(Box::new(fix_type(*x)), structret_type(&t))
                }
                Expr::Deref(x, t) => {
                    Expr::Deref(Box::new(fix_type(*x)), structret_type(&t))
                }
                Expr::Field(x, m, t) => {
                    Expr::Field(Box::new(fix_type(*x)), m, structret_type(&t))
                }
                Expr::AddrOf(x, t) => {
                    Expr::AddrOf(Box::new(fix_type(*x)), structret_type(&t))
                }
                other => other,
            }
        }
        fix_type(e)
    }

    pub fn call(
        &mut self,
        f: Expr,
        args: Vec<Expr>,
        cty: &Type,
        effects: bool,
        _outer: Option<()>,
    ) -> Expr {
        let sty = Self::callee_composite(&f.ty());
        let f2 = self.callee_expr(f);
        let args2 = self.args_in_order(args, false);
        match sty {
            None => Expr::Call(Box::new(f2), args2, cty.clone()),
            Some(sty) => {
                let tmp = self.fresh_tmp(&sty);
                let tmp_var = Expr::Var(tmp.clone(), sty.clone());
                let mut cargs = vec![Expr::AddrOf(
                    Box::new(tmp_var.clone()),
                    Type::Ptr(Box::new(sty.clone()), Attr::none()),
                )];
                cargs.extend(args2);
                let call = Expr::Call(Box::new(f2), cargs, Type::Void(VQ::default()));
                if effects {
                    call
                } else {
                    Expr::Comma(
                        Box::new(call),
                        Box::new(Expr::ValOf(Box::new(tmp_var), sty.clone())),
                        sty,
                    )
                }
            }
        }
    }

    /// The arguments of a call in StructPassing's order:
    /// `transf_arguments` transforms the last one first; `List.map`
    /// (`fwd`) the first one first.
    fn args_in_order(&mut self, args: Vec<Expr>, fwd: bool) -> Vec<Expr> {
        if fwd {
            return args.into_iter().map(|a| self.expr(a, false, false)).collect();
        }
        let mut out: Vec<Expr> = args.into_iter().rev().map(|a| self.expr(a, false, false)).collect();
        out.reverse();
        out
    }

    /// StructPassing.transf_stmt, in OCaml's evaluation order (the
    /// arguments of a constructor right to left: `Sseq(s1, s2)`
    /// transforms `s2` first), which is the creation order of the
    /// temporaries.
    pub fn stmt(&mut self, s: Stmt) -> Stmt {
        match s {
            Stmt::Do(e) => Stmt::Do(self.expr(e, true, true)),
            Stmt::Seq(a, b) => {
                let b2 = self.stmt(*b);
                let a2 = self.stmt(*a);
                Stmt::Seq(Box::new(a2), Box::new(b2))
            }
            Stmt::If(e, a, b) => {
                let b2 = self.stmt(*b);
                let a2 = self.stmt(*a);
                let e2 = self.expr(e, false, false);
                Stmt::If(e2, Box::new(a2), Box::new(b2))
            }
            Stmt::While(e, b) => {
                let b2 = self.stmt(*b);
                let e2 = self.expr(e, false, false);
                Stmt::While(e2, Box::new(b2))
            }
            Stmt::DoWhile(e, b) => {
                // `Sdowhile(transf_stmt s1, transf_expr Val e)`
                let e2 = self.expr(e, false, false);
                let b2 = self.stmt(*b);
                Stmt::DoWhile(e2, Box::new(b2))
            }
            Stmt::For(a, e, b, c) => {
                // `Sfor(s1, e, s2, s3)`: s3, s2, e, s1
                let c2 = self.stmt(*c);
                let b2 = self.stmt(*b);
                let e2 = self.expr(e, false, false);
                let a2 = self.stmt(*a);
                Stmt::For(Box::new(a2), e2, Box::new(b2), Box::new(c2))
            }
            Stmt::Return(None) => Stmt::Return(None),
            Stmt::Return(Some(e)) => {
                let e2 = self.expr(e, false, false);
                match &self.own_res {
                    None => Stmt::Return(Some(e2)),
                    Some(sty) => {
                        let dest = Expr::Deref(
                            Box::new(Expr::ValOf(
                                Box::new(Expr::Var(
                                    "\u{2}resparam".to_string(),
                                    Type::Ptr(Box::new(sty.clone()), Attr::none()),
                                )),
                                Type::Ptr(Box::new(sty.clone()), Attr::none()),
                            )),
                            sty.clone(),
                        );
                        Stmt::Seq(
                            Box::new(Stmt::Do(Expr::Assign(
                                Box::new(dest),
                                Box::new(e2),
                                sty.clone(),
                            ))),
                            Box::new(Stmt::Return(None)),
                        )
                    }
                }
            }
            Stmt::Switch(e, cs) => {
                // `Sswitch(e, s1)`: the body (its last case first), then e
                let mut cs2: Vec<(Option<BigInt>, Stmt)> = cs
                    .into_iter()
                    .rev()
                    .map(|(c, s)| (c, self.stmt(s)))
                    .collect();
                cs2.reverse();
                let e2 = self.expr(e, false, false);
                Stmt::Switch(e2, cs2)
            }
            Stmt::Label(l, s) => {
                let s2 = self.stmt(*s);
                Stmt::Label(l, Box::new(s2))
            }
            Stmt::Case(v, s) => {
                let s2 = self.stmt(*s);
                Stmt::Case(v, Box::new(s2))
            }
            Stmt::Default(s) => {
                let s2 = self.stmt(*s);
                Stmt::Default(Box::new(s2))
            }
            other => other,
        }
    }
}

fn cty_of(e: &Expr) -> Type {
    e.ty()
}

impl Parser {
    pub fn struct_pass_transform(
        &mut self,
        ret: Type,
        cc: CallConv,
        params: Vec<(String, Type)>,
        vars: Vec<(String, Type)>,
        body: Stmt,
    ) -> (Type, CallConv, Vec<(String, Type)>, Vec<(String, Type)>, Stmt) {
        let own = matches!(ret, Type::Struct(..) | Type::Union(..));
        let mut sp = StructPassing::new(&ret);
        let mut body = sp.stmt(body);
        // StructPassing's temporaries are fresh identities with base
        // `_res`, appended to `fd_locals` after the function's own
        // locals (StructPassing `fd_locals = locals @ temps`).
        let n_temps = sp.temps.len();
        // rewrite the temporary placeholders in the body
        fn rename_in_expr(e: &mut Expr, map: &std::collections::HashMap<String, String>) {
            match e {
                Expr::Var(n, _) => {
                    if let Some(r) = map.get(n) {
                        *n = r.clone();
                    }
                }
                Expr::Field(a, _, _) | Expr::ValOf(a, _) | Expr::Deref(a, _)
                | Expr::AddrOf(a, _) | Expr::Cast(a, _) | Expr::UnOp(_, a, _)
                | Expr::PostIncr(_, a, _) => rename_in_expr(a, map),
                Expr::BinOp(_, a, b, _) | Expr::SeqAnd(a, b, _) | Expr::SeqOr(a, b, _)
                | Expr::Assign(a, b, _) | Expr::Comma(a, b, _) => {
                    rename_in_expr(a, map);
                    rename_in_expr(b, map);
                }
                Expr::AssignOp(_, a, b, _, _) => {
                    rename_in_expr(a, map);
                    rename_in_expr(b, map);
                }
                Expr::Cond(a, b, c, _) => {
                    rename_in_expr(a, map);
                    rename_in_expr(b, map);
                    rename_in_expr(c, map);
                }
                Expr::Call(f, args, _) => {
                    rename_in_expr(f, map);
                    for a in args {
                        rename_in_expr(a, map);
                    }
                }
                Expr::Builtin(_, _, args, _) => {
                    for a in args {
                        rename_in_expr(a, map);
                    }
                }
                Expr::Paren(a, _, _) | Expr::Plus(a) => rename_in_expr(a, map),
                _ => {}
            }
        }
        fn rename_in_stmt(s: &mut Stmt, map: &std::collections::HashMap<String, String>) {
            match s {
                Stmt::Do(e) => rename_in_expr(e, map),
                Stmt::Seq(a, b) => {
                    rename_in_stmt(a, map);
                    rename_in_stmt(b, map);
                }
                Stmt::If(e, a, b) => {
                    rename_in_expr(e, map);
                    rename_in_stmt(a, map);
                    rename_in_stmt(b, map);
                }
                Stmt::While(e, a) | Stmt::DoWhile(e, a) => {
                    rename_in_expr(e, map);
                    rename_in_stmt(a, map);
                }
                Stmt::For(a, e, b, c) => {
                    rename_in_stmt(a, map);
                    rename_in_expr(e, map);
                    rename_in_stmt(b, map);
                    rename_in_stmt(c, map);
                }
                Stmt::Return(Some(e)) => rename_in_expr(e, map),
                Stmt::Switch(e, cs) => {
                    rename_in_expr(e, map);
                    for (_, x) in cs {
                        rename_in_stmt(x, map);
                    }
                }
                Stmt::Label(_, x) | Stmt::Case(_, x) | Stmt::Default(x) => {
                    rename_in_stmt(x, map)
                }
                _ => {}
            }
        }
        let mut map: std::collections::HashMap<String, String> = std::collections::HashMap::new();
        let mut temp_vars: Vec<(String, Type)> = Vec::new();
        for i in 0..n_temps {
            let tid = self.new_id("_res");
            let enc = id_str(tid);
            map.insert(format!("\u{2}tmp{}", i), enc.clone());
            temp_vars.push((enc, sp.temps[i].1.clone()));
        }
        let res_enc = if own {
            let rid = self.new_id("_res");
            let enc = id_str(rid);
            map.insert("\u{2}resparam".to_string(), enc.clone());
            enc
        } else {
            String::new()
        };
        rename_in_stmt(&mut body, &map);
        // the types of every expression, parameter and local
        // (StructPassing.transf_expr, transf_funparams, transf_decl)
        structret_stmt_types(&mut body);
        let params: Vec<(String, Type)> =
            params.into_iter().map(|(n, t)| (n, structret_type(&t))).collect();
        let vars: Vec<(String, Type)> =
            vars.into_iter().map(|(n, t)| (n, structret_type(&t))).collect();
        let ret = if own { ret } else { structret_type(&ret) };
        let mut vars2 = vars;
        // `fd_locals = locals @ temps`, the temporaries in creation
        // order (`Transform.get_temps`); `stmt` creates them in OCaml's
        // evaluation order
        vars2.extend(temp_vars);
        if own {
            let mut params2 = vec![(res_enc, Type::Ptr(Box::new(ret.clone()), Attr::none()))];
            params2.extend(params);
            // (the variadic count includes the destination parameter)
            let vararg = cc.vararg.as_ref().map(|_| BigInt::from_i128(params2.len() as i128));
            (
                Type::Void(VQ::default()),
                CallConv { structret: true, vararg, ..cc },
                params2,
                vars2,
                body,
            )
        } else {
            (ret, cc, params, vars2, body)
        }
    }
}

/// SwitchNorm's label numbering (`gen_label`, one global counter): the
/// unstructured switches are normalized by `transform_stmt`, which
/// rebuilds `Sseq`, `Sif` and `Sfor` with OCaml constructors, evaluated
/// right to left, and a switch after its body.  So the provisional names
/// `@~N` of each switch (its cases, then its end label, numbered in
/// creation order) get their final numbers in that order.
pub fn renumber_switch_labels(body: &mut Stmt, counter: &mut i64, ranges: &HashMap<i64, i64>) {
    fn temp(l: &str) -> Option<i64> {
        l.strip_prefix("@~").and_then(|n| n.parse().ok())
    }
    fn visit(s: &Stmt, counter: &mut i64, map: &mut HashMap<i64, i64>, ranges: &HashMap<i64, i64>) {
        match s {
            Stmt::Seq(a, b) | Stmt::If(_, a, b) => {
                visit(b, counter, map, ranges);
                visit(a, counter, map, ranges);
            }
            Stmt::For(a, _, b, c) => {
                visit(c, counter, map, ranges);
                visit(b, counter, map, ranges);
                visit(a, counter, map, ranges);
            }
            Stmt::While(_, a) | Stmt::DoWhile(_, a) | Stmt::Label(_, a) | Stmt::Case(_, a) | Stmt::Default(a) => {
                visit(a, counter, map, ranges)
            }
            Stmt::Switch(_, cs) => {
                // the dispatch of an unstructured switch: gotos to its labels
                let gotos: Vec<i64> = cs
                    .iter()
                    .filter_map(|(_, b)| match b {
                        Stmt::Goto(l) => temp(l),
                        _ => None,
                    })
                    .collect();
                if !gotos.is_empty() && gotos.len() == cs.len() {
                    let first = *gotos.iter().min().unwrap();
                    // (the cases' labels, then the end label, contiguous)
                    let end = ranges.get(&first).copied().unwrap_or(first);
                    for t in first..=end {
                        if !map.contains_key(&t) {
                            *counter += 1;
                            map.insert(t, *counter);
                        }
                    }
                } else {
                    for (_, b) in cs.iter().rev() {
                        visit(b, counter, map, ranges);
                    }
                }
            }
            _ => {}
        }
    }
    fn rename(s: &mut Stmt, map: &HashMap<i64, i64>) {
        let f = |l: &mut String| {
            if let Some(t) = temp(l) {
                if let Some(n) = map.get(&t) {
                    *l = format!("@{}", n);
                }
            }
        };
        match s {
            Stmt::Seq(a, b) | Stmt::If(_, a, b) => {
                rename(a, map);
                rename(b, map);
            }
            Stmt::For(a, _, b, c) => {
                rename(a, map);
                rename(b, map);
                rename(c, map);
            }
            Stmt::While(_, a) | Stmt::DoWhile(_, a) | Stmt::Case(_, a) | Stmt::Default(a) => rename(a, map),
            Stmt::Label(l, a) => {
                f(l);
                rename(a, map);
            }
            Stmt::Goto(l) => f(l),
            Stmt::Switch(_, cs) => {
                for (_, b) in cs.iter_mut() {
                    rename(b, map);
                }
            }
            _ => {}
        }
    }
    let mut map = HashMap::new();
    visit(body, counter, &mut map, ranges);
    rename(body, &map);
}

/// The source expression has Elab's type `long double` (this exporter types
/// it `double`): a `long double` constant, or an arithmetic operator,
/// conditional or comma whose result type it is.
pub fn raw_is_long_double(r: &Raw) -> bool {
    match r {
        Raw::Float(_, k) => *k == FloatKind::LongDouble,
        Raw::Unary(op, e) if matches!(op.as_str(), "paren" | "+" | "-") => raw_is_long_double(e),
        Raw::Bin(op, a, b) if matches!(op.as_str(), "+" | "-" | "*" | "/") => raw_is_long_double(a) || raw_is_long_double(b),
        Raw::Tern(_, a, b) => raw_is_long_double(a) || raw_is_long_double(b),
        Raw::Comma(_, b) => raw_is_long_double(b),
        _ => false,
    }
}
