// SPDX-License-Identifier: LGPL-2.1-or-later
// Copyright (c) Institut National de Recherche en Informatique et en Automatique
// (INRIA): the CompCert 3.17 sources this file is ported from.
// Copyright (c) 2026 Meta Platforms, Inc. and affiliates: the Rust port.
//
// MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file is a Rust port
// of `cparser/Elab.ml`, `cparser/Cutil.ml` and `cparser/Unblock.ml` (and of
// our `tools/lgpl-exporter/CInitData.ml`) of CompCert 3.17, written for
// csyntax2sexp-rs and changed since 2026-11-25 (the date of each change: the
// version history of the development repository). It is distributed solely
// under LGPL-2.1-or-later (the GNU Lesser General Public License, version 2.1
// or, at your option, any later version); the INRIA Non-Commercial License
// Agreement named in CompCert's original notices does not apply.

//! Initializers: a port of the elaboration of initializers of
//! `cparser/Elab.ml` (C99 6.7.8: module `I`, the initialization state
//! as a zipper, `elab_designator`, `elab_list` / `elab_item` /
//! `elab_single`, `init_char_array_string`, `fixup_typ`), of
//! `Cutil.default_init`, and of the two consumers of the resulting
//! `C.init` tree: `tools/lgpl-exporter/CInitData.ml` (global
//! initializers to `init_data` lists, through the byte image of
//! `Parser::write_item`) and `cparser/Unblock.ml`'s `local_initializer`
//! (local initializers to assignments).

use crate::ast::*;
use crate::big::BigInt;
use crate::lexer::IntSuffix;
use crate::parser::*;

/// One designator of a designation (`.name` or `[index]`, the index
/// already evaluated by `Ceval.integer_expr`).
#[derive(Clone, Debug)]
pub enum Desig {
    Field(String),
    Index(BigInt),
}

/// Elab's `C.init`.  `Zero` is the scalar leaf of `Cutil.default_init`
/// (`intconst 0`, `floatconst0` or `nullconst`, converted to the type
/// of the object it initializes).
#[derive(Clone, Debug)]
pub enum EInit {
    Zero,
    Single(Raw),
    Array(Vec<EInit>),
    Struct(Vec<(String, EInit)>),
    Union(String, Box<EInit>),
}

impl EInit {
    /// The expressions of the tree, in tree order.
    pub fn leaves(&self) -> Vec<&Raw> {
        fn go<'a>(i: &'a EInit, out: &mut Vec<&'a Raw>) {
            match i {
                EInit::Zero => {}
                EInit::Single(r) => out.push(r),
                EInit::Array(il) => il.iter().for_each(|i| go(i, out)),
                EInit::Struct(fl) => fl.iter().for_each(|(_, i)| go(i, out)),
                EInit::Union(_, i) => go(i, out),
            }
        }
        let mut out = Vec::new();
        go(self, &mut out);
        out
    }
}

/// A field of a struct or union, as Elab's `field` (name and type).
#[derive(Clone, Debug)]
struct Field {
    name: String,
    ty: Type,
    /// A flexible array member (incomplete array type).
    flex: bool,
}

/// The zipper of `Elab.I.zipinit`.
#[derive(Clone, Debug)]
enum Zip {
    Top(Type),
    Array {
        up: Box<Zip>,
        elt: Type,
        size: Option<i128>,
        before: Vec<EInit>, // in order
        idx: i128,
        after: Vec<EInit>, // reversed: the next one last
    },
    Struct {
        up: Box<Zip>,
        before: Vec<(String, EInit)>, // in order
        fld: Field,
        after: Vec<(String, EInit)>, // reversed: the next one last
    },
    Union {
        up: Box<Zip>,
        fld: Field,
    },
}

type ZI = (Zip, EInit);

enum Res<T> {
    Ok(T),
    NotFound,
    Unsupported,
    /// `z_next` past the last element: the zipper back at the top.
    End(T),
}

fn index_below(idx: i128, sz: Option<i128>) -> bool {
    match sz {
        None => true,
        Some(sz) => idx < sz,
    }
}

/// The items of a zipper level back in order: `before`, the current
/// one, then `after` (stored reversed).
fn close<T>(mut before: Vec<T>, i: T, mut after: Vec<T>) -> Vec<T> {
    before.push(i);
    after.reverse();
    before.extend(after);
    before
}

/// An anonymous struct or union member (Elab's `fld_anonymous`).
fn is_anonymous(f: &Field) -> bool {
    f.name.starts_with("<anon>_")
}

fn zipname(z: &Zip, root: &str) -> String {
    match z {
        Zip::Top(_) => root.to_string(),
        Zip::Array { up, idx, .. } => format!("{}[{}]", zipname(up, root), idx),
        Zip::Struct { up, fld, .. } | Zip::Union { up, fld } => {
            format!("{}.{}", zipname(up, root), fld.name)
        }
    }
}

/// Is `t` a struct or union whose definition has a member `name`
/// (`Elab.I.has_member`: direct members only)?
fn strip_paren(r: &Raw) -> &Raw {
    match r {
        Raw::Unary(op, e) if op == "paren" => strip_paren(e),
        _ => r,
    }
}

impl Parser {
    /// The named fields of a struct or union, in declaration order
    /// (Elab's `ci_members` without the unnamed ones: anonymous
    /// bit-fields), with their declared types.
    fn named_fields(&self, id: &str) -> Result<Vec<Field>, PErr> {
        let info = self
            .composites
            .get(id)
            .filter(|i| i.complete)
            .ok_or_else(|| self.err("variable has incomplete type"))?;
        Ok(info
            .def
            .members
            .iter()
            .filter_map(|m| match m {
                Member::Plain(n, t) if !n.is_empty() => Some(Field {
                    name: n.clone(),
                    ty: t.clone(),
                    flex: self.flex_members.contains(&(id.to_string(), n.clone())),
                }),
                Member::Bitfield(n, sz, sg, at, _, _) if !n.is_empty() => Some(Field {
                    name: n.clone(),
                    ty: Type::Int(*sz, *sg, at.clone()),
                    flex: false,
                }),
                _ => None,
            })
            .collect())
    }

    /// `Cutil.default_init`.
    pub fn default_init(&self, ty: &Type) -> Result<EInit, PErr> {
        match ty {
            Type::Int(..) | Type::Long(..) | Type::Float(..) | Type::Ptr(..) => Ok(EInit::Zero),
            Type::Array(..) => Ok(EInit::Array(vec![])),
            Type::Struct(id, _) => {
                let mut out = Vec::new();
                for f in self.named_fields(id)? {
                    let d = self.default_init(&f.ty)?;
                    out.push((f.name, d));
                }
                Ok(EInit::Struct(out))
            }
            Type::Union(id, _) => match self.named_fields(id)?.into_iter().next() {
                Some(f) => {
                    let d = self.default_init(&f.ty)?;
                    Ok(EInit::Union(f.name, Box::new(d)))
                }
                None => Err(self.err("variable has incomplete type")),
            },
            _ => Err(self.err("variable has incomplete type")),
        }
    }

    // ---- Elab.I --------------------------------------------------------

    fn z_typeof(z: &Zip) -> Type {
        match z {
            Zip::Top(t) => t.clone(),
            Zip::Array { elt, .. } => elt.clone(),
            Zip::Struct { fld, .. } | Zip::Union { fld, .. } => fld.ty.clone(),
        }
    }

    /// The size of an array type at the current point: `None` for the
    /// incomplete outermost array of the declaration (`int a[] = ...`).
    fn z_array_size(z: &Zip, n: &BigInt, top_unsized: bool) -> Option<i128> {
        if Self::z_unsized(z, top_unsized) {
            None
        } else {
            Some(n.to_i128().unwrap_or(0))
        }
    }

    /// Has the (array) type at the current point no size: the object's
    /// own incomplete array type, or a flexible array member?
    fn z_unsized(z: &Zip, top_unsized: bool) -> bool {
        match z {
            Zip::Top(_) => top_unsized,
            Zip::Struct { fld, .. } | Zip::Union { fld, .. } => fld.flex,
            Zip::Array { .. } => false,
        }
    }

    /// Field `name` of the struct or union type `ty`.
    fn field_of(&self, ty: &Type, name: &str) -> Field {
        if let Type::Struct(id, _) | Type::Union(id, _) = ty {
            if let Ok(fs) = self.named_fields(id) {
                if let Some(f) = fs.into_iter().find(|f| f.name == name) {
                    return f;
                }
            }
        }
        Field { name: name.to_string(), ty: t_int32(), flex: false }
    }

    fn z_to_top(zi: ZI) -> ZI {
        let (z, i) = zi;
        match z {
            Zip::Top(_) => (z, i),
            Zip::Array { up, before, after, .. } => Self::z_to_top((*up, EInit::Array(close(before, i, after)))),
            Zip::Struct { up, before, fld, after } => {
                Self::z_to_top((*up, EInit::Struct(close(before, (fld.name, i), after))))
            }
            Zip::Union { up, fld } => Self::z_to_top((*up, EInit::Union(fld.name, Box::new(i)))),
        }
    }

    fn z_next(&self, zi: ZI) -> Res<ZI> {
        let (z, i) = zi;
        match z {
            // past the end: the whole initializer, given back
            Zip::Top(_) => Res::End((z, i)),
            Zip::Array { up, elt, size, mut before, idx, mut after } => {
                let idx2 = idx + 1;
                if index_below(idx2, size) {
                    let head = match after.pop() {
                        Some(h) => h,
                        None => match self.default_init(&elt) {
                            Ok(d) => d,
                            Err(_) => return Res::Unsupported,
                        },
                    };
                    before.push(i);
                    Res::Ok((Zip::Array { up, elt, size, before, idx: idx2, after }, head))
                } else {
                    self.z_next((*up, EInit::Array(close(before, i, after))))
                }
            }
            Zip::Struct { up, mut before, fld, mut after } => match after.pop() {
                None => self.z_next((*up, EInit::Struct(close(before, (fld.name, i), after)))),
                Some((n1, i1)) => {
                    let f1 = self.field_of(&Self::z_typeof(&up), &n1);
                    before.push((fld.name.clone(), i));
                    Res::Ok((Zip::Struct { up, before, fld: f1, after }, i1))
                }
            },
            Zip::Union { up, fld } => self.z_next((*up, EInit::Union(fld.name, Box::new(i)))),
        }
    }

    fn z_first(&self, zi: ZI, top_unsized: bool) -> Res<ZI> {
        let ty = Self::z_typeof(&zi.0);
        let (z, i) = zi;
        match (&ty, i) {
            (Type::Array(elt, n, _), EInit::Array(il)) => {
                let size = Self::z_array_size(&z, n, top_unsized);
                if index_below(0, size) {
                    let mut after = il;
                    after.reverse();
                    let head = match after.pop() {
                        Some(h) => h,
                        None => match self.default_init(elt) {
                            Ok(d) => d,
                            Err(_) => return Res::Unsupported,
                        },
                    };
                    Res::Ok((
                        Zip::Array { up: Box::new(z), elt: (**elt).clone(), size, before: vec![], idx: 0, after },
                        head,
                    ))
                } else {
                    Res::NotFound
                }
            }
            (Type::Struct(_, _), EInit::Struct(mut flds)) => {
                flds.reverse();
                let Some((n1, i1)) = flds.pop() else { return Res::NotFound };
                let f1 = self.field_of(&ty, &n1);
                Res::Ok((
                    Zip::Struct { up: Box::new(z), before: vec![], fld: f1, after: flds },
                    i1,
                ))
            }
            (Type::Union(id, _), EInit::Union(cur, ci)) => {
                let fs = match self.named_fields(id) {
                    Ok(f) => f,
                    Err(_) => return Res::NotFound,
                };
                match fs.into_iter().next() {
                    None => Res::NotFound,
                    Some(f1) => {
                        let init = if f1.name == cur {
                            *ci
                        } else {
                            match self.default_init(&f1.ty) {
                                Ok(d) => d,
                                Err(_) => return Res::Unsupported,
                            }
                        };
                        Res::Ok((Zip::Union { up: Box::new(z), fld: f1 }, init))
                    }
                }
            }
            (Type::Struct(..) | Type::Union(..), EInit::Single(_)) => Res::Unsupported,
            (_, i) => Res::Ok((z, i)),
        }
    }

    fn z_index(&self, zi: ZI, n: &BigInt, top_unsized: bool) -> Res<ZI> {
        let ty = Self::z_typeof(&zi.0);
        let (z, i) = zi;
        match (&ty, i) {
            (Type::Array(elt, sz, _), EInit::Array(il)) => {
                let size = Self::z_array_size(&z, sz, top_unsized);
                let n = match n.to_i128() {
                    Some(n) => n,
                    None => return Res::NotFound,
                };
                if n >= 0 && index_below(n, size) {
                    let dfl = match self.default_init(elt) {
                        Ok(d) => d,
                        Err(_) => return Res::Unsupported,
                    };
                    let mut before = Vec::new();
                    let mut after = il;
                    after.reverse();
                    let mut p = 0i128;
                    while p != n {
                        before.push(after.pop().unwrap_or_else(|| dfl.clone()));
                        p += 1;
                    }
                    let head = after.pop().unwrap_or_else(|| dfl.clone());
                    Res::Ok((Zip::Array { up: Box::new(z), elt: (**elt).clone(), size, before, idx: n, after }, head))
                } else {
                    Res::NotFound
                }
            }
            _ => Res::NotFound,
        }
    }

    /// `Elab.I.has_member`: does the struct or union type `ty` have a
    /// member `name` (`Env.find_*_member`, through anonymous members)?
    fn has_member(&self, ty: &Type, name: &str) -> bool {
        match ty {
            Type::Struct(id, _) | Type::Union(id, _) => self.member_chain(id, name).is_some(),
            _ => false,
        }
    }

    fn z_member(&self, zi: ZI, name: &str) -> Res<ZI> {
        let ty = Self::z_typeof(&zi.0);
        let (z, i) = zi;
        match (&ty, i) {
            (Type::Struct(_, _), EInit::Struct(flds)) => {
                let mut before = Vec::new();
                let mut rest = flds.into_iter();
                while let Some((n, fi)) = rest.next() {
                    let f = self.field_of(&ty, &n);
                    if n == name {
                        let after: Vec<_> = rest.rev().collect();
                        return Res::Ok((Zip::Struct { up: Box::new(z), before, fld: f, after }, fi));
                    } else if is_anonymous(&f) && self.has_member(&f.ty, name) {
                        let after: Vec<_> = rest.rev().collect();
                        let zi2 = (Zip::Struct { up: Box::new(z), before, fld: f, after }, fi);
                        return self.z_member(zi2, name);
                    }
                    before.push((n, fi));
                }
                Res::NotFound
            }
            (Type::Union(id, _), EInit::Union(cur, ci)) => {
                let fs = match self.named_fields(id) {
                    Ok(f) => f,
                    Err(_) => return Res::NotFound,
                };
                // the most recently activated member first, keeping its
                // initializer
                let fc = self.field_of(&ty, &cur);
                if cur == name {
                    return Res::Ok((Zip::Union { up: Box::new(z), fld: fc }, *ci));
                } else if is_anonymous(&fc) && self.has_member(&fc.ty, name) {
                    return self.z_member((Zip::Union { up: Box::new(z), fld: fc }, *ci), name);
                }
                // another member: a new default initializer
                for f1 in fs {
                    if f1.name == name || (is_anonymous(&f1) && self.has_member(&f1.ty, name)) {
                        let d = match self.default_init(&f1.ty) {
                            Ok(d) => d,
                            Err(_) => return Res::Unsupported,
                        };
                        let direct = f1.name == name;
                        let zi2 = (Zip::Union { up: Box::new(z), fld: f1 }, d);
                        return if direct { Res::Ok(zi2) } else { self.z_member(zi2, name) };
                    }
                }
                Res::NotFound
            }
            (Type::Struct(..) | Type::Union(..), EInit::Single(_)) => Res::Unsupported,
            _ => Res::NotFound,
        }
    }

    // ---- Elab.elab_designator / elab_init ------------------------------

    fn elab_designator(
        &self,
        root: &str,
        mut zi: ZI,
        desig: &[Desig],
        top_unsized: bool,
    ) -> Result<ZI, PErr> {
        for d in desig {
            let name = zipname(&zi.0, root);
            let r = match d {
                Desig::Field(f) => self.z_member(zi, f),
                Desig::Index(n) => self.z_index(zi, n, top_unsized),
            };
            zi = match r {
                Res::Ok(z) => z,
                Res::NotFound | Res::End(_) => {
                    return Err(match d {
                        Desig::Field(f) => self.err(format!("{} has no member named {}", name, f)),
                        Desig::Index(n) => self.err(format!(
                            "array index {} within {} exceeds array bounds",
                            n.to_decimal(),
                            name
                        )),
                    })
                }
                Res::Unsupported => {
                    return Err(self.err(format!(
                        "unsupported reinitialization of {} that was previously initialized as a whole",
                        name
                    )))
                }
            };
        }
        Ok(zi)
    }

    /// `Elab.elab_init` + `fixup_typ`: the initializer tree of an object
    /// of type `ty` named `root`, and its completed type.  `top_unsized`:
    /// the outermost array type of `ty` has no size (`int a[] = ...`).
    pub fn elab_initializer(
        &mut self,
        root: &str,
        ty: &Type,
        top_unsized: bool,
        ie: &RawInit,
    ) -> Result<(Type, EInit), PErr> {
        if matches!(ty, Type::Fun(..)) {
            return Err(self.err("illegal initializer (only variables can be initialized)"));
        }
        let top = (Zip::Top(ty.clone()), self.default_init(ty)?);
        let mut cx = InitCx { root: root.to_string(), top_unsized };
        let init = Self::z_to_top(self.elab_item(&mut cx, top, ie)?).1;
        let ty2 = match (ty, &init) {
            (Type::Array(el, _, at), EInit::Array(il)) if top_unsized => {
                Type::Array(el.clone(), BigInt::from_i128(il.len() as i128), at.clone()).sized()
            }
            _ => ty.clone(),
        };
        Ok((ty2, init))
    }

    /// `Elab.elab_list`, iterative: each item is placed by `elab_item`,
    /// which returns the zipper positioned on it.
    fn elab_list(
        &mut self,
        cx: &mut InitCx,
        zi: ZI,
        il: &[(Vec<Desig>, RawInit)],
        first: bool,
    ) -> Result<EInit, PErr> {
        let mut zi = zi;
        let mut first = first;
        for (desig, item) in il {
            let zi2 = if desig.is_empty() {
                let name = zipname(&zi.0, &cx.root);
                let top_ty = Self::z_typeof(&zi.0);
                let r = if first { self.z_first(zi, cx.top_unsized) } else { self.z_next(zi) };
                match r {
                    // excess elements: a warning, the rest is ignored
                    Res::End(zi) => return Ok(Self::z_to_top(zi).1),
                    // an aggregate without elements, at the start of its
                    // brace list (its default initializer)
                    Res::NotFound => return self.default_init(&top_ty),
                    Res::Ok(zi2) => zi2,
                    Res::Unsupported => {
                        return Err(self.err(format!(
                            "unsupported reinitialization of {} that was previously initialized as a whole",
                            name
                        )))
                    }
                }
            } else {
                self.elab_designator(&cx.root, Self::z_to_top(zi), desig, cx.top_unsized)?
            };
            zi = self.elab_item(cx, zi2, item)?;
            first = false;
        }
        Ok(Self::z_to_top(zi).1)
    }

    /// `Elab.elab_item`: places `item` at the zipper's position; returns
    /// the zipper on it (the caller continues with the next item).
    fn elab_item(&mut self, cx: &mut InitCx, zi: ZI, item: &RawInit) -> Result<ZI, PErr> {
        let ty = Self::z_typeof(&zi.0);
        // char array = "string literal", wchar array = L"wide literal"
        let lit = match item {
            RawInit::Single(e) => Some(strip_paren(e)),
            RawInit::List(items) if items.len() == 1 => match &items[0].1 {
                RawInit::Single(e) => Some(strip_paren(e)),
                _ => None,
            },
            _ => None,
        };
        if let (Some(lit @ (Raw::Str(_) | Raw::WideStr(..))), Type::Array(elt, n, _)) = (lit, &ty) {
            if is_integer(elt) {
                let sz = Self::z_array_size(&zi.0, n, cx.top_unsized);
                let codes: Vec<i128> = match lit {
                    Raw::Str(b) => {
                        if !matches!(&**elt, Type::Int(IntSize::I8, _, _)) {
                            return Err(self.err(
                                "initialization of an array of non-char elements with a string literal",
                            ));
                        }
                        b.iter().map(|c| *c as i128).collect()
                    }
                    Raw::WideStr(c, k) => {
                        if elt.noattr() != char_kind_type(*k) {
                            return Err(self.err(
                                "type mismatch between array destination and wide string literal",
                            ));
                        }
                        c.iter().map(|c| *c as i128).collect()
                    }
                    _ => unreachable!(),
                };
                let size = sz.unwrap_or(codes.len() as i128 + 1);
                let mut elems = Vec::new();
                for k in 0..size.max(0) {
                    let c = codes.get(k as usize).copied().unwrap_or(0);
                    // Elab.init_int_array_wstring: `intconst c IInt` (an
                    // int whatever the value: 32-bit payload)
                    let c = if c >= 1 << 31 && c < 1 << 32 { c - (1 << 32) } else { c };
                    elems.push(EInit::Single(Raw::Int(
                        BigInt::from_i128(c),
                        IntSuffix { unsigned: false, long: false, llong: false, hex: false },
                    )));
                }
                return Ok((zi.0, EInit::Array(elems)));
            }
        }
        match item {
            RawInit::List(items) => {
                let name = zipname(&zi.0, &cx.root);
                let sub_top = (Zip::Top(ty.clone()), self.default_init(&ty)?);
                // a brace list starts from the top of the current
                // subobject: only the object itself may have an
                // incomplete array type
                let no_size = Self::z_unsized(&zi.0, cx.top_unsized);
                let mut sub = InitCx { root: name, top_unsized: no_size };
                let ini = self.elab_list(&mut sub, sub_top, items, true)?;
                Ok((zi.0, ini))
            }
            RawInit::Single(a) => self.elab_single(cx, zi, a),
        }
    }

    fn elab_single(&mut self, cx: &mut InitCx, zi: ZI, a: &Raw) -> Result<ZI, PErr> {
        let ty = Self::z_typeof(&zi.0);
        match &ty {
            Type::Int(..) | Type::Long(..) | Type::Float(..) | Type::Ptr(..) => {
                // Elab.check_init_type (Elab.ml 1347, valid_assignment /
                // valid_cast), for every scalar of the initializer
                if self.init_leaf_check {
                    self.check_init_raw(&ty, a)?;
                }
                Ok((zi.0, EInit::Single(a.clone())))
            }
            Type::Struct(..) | Type::Union(..) | Type::Array(..) => {
                if matches!(ty, Type::Struct(..) | Type::Union(..)) {
                    let at = self.typeof_raw(a)?;
                    let same = match (&ty, &at) {
                        (Type::Struct(x, _), Type::Struct(y, _))
                        | (Type::Union(x, _), Type::Union(y, _)) => x == y,
                        _ => false,
                    };
                    if same {
                        return Ok((zi.0, EInit::Single(a.clone())));
                    }
                }
                if matches!(zi.0, Zip::Top(_)) {
                    return Err(self.err("invalid initializer, an initializer list was expected"));
                }
                let name = zipname(&zi.0, &cx.root);
                match self.z_first(zi, cx.top_unsized) {
                    Res::Ok(zi2) => self.elab_single(cx, zi2, a),
                    Res::NotFound | Res::End(_) => Err(self.err(format!(
                        "initializer for aggregate {} with no elements requires explicit braces",
                        name
                    ))),
                    Res::Unsupported => Err(self.err(format!(
                        "unsupported reinitialization of {} that was previously initialized as a whole",
                        name
                    ))),
                }
            }
            _ => Err(self.err(format!("impossible to initialize {}", zipname(&zi.0, &cx.root)))),
        }
    }

    // ---- CInitData.init: global initializers ----------------------------

    /// `CInitData.transl_init`: the `init_data` list of an object of
    /// type `ty` initialized by `init`.
    pub fn transl_init(&mut self, name: &str, ty: &Type, init: &EInit) -> Result<Vec<InitData>, PErr> {
        let mut writes = Writes::new();
        self.cinit_leaves = self.init_leaf_exprs.get(name).cloned().unwrap_or_default();
        self.cinit_pos = 0;
        self.cinit(&mut writes, 0, ty, init)?;
        let total = self.sizeof(ty).unwrap_or(0);
        // CInitData.store: an item past the end of the object (a bit-field
        // carrier of an under-aligned struct)
        if writes.iter().any(|(o, it)| *o + init_size(it) > total) {
            return Err(self.err("initializer element is not a compile-time constant (initializer outside the object)"));
        }
        Ok(finalize_init(total, &writes))
    }

    /// The next leaf of the initializer being translated (in `leaves`
    /// order), as elaborated at its declaration.
    fn next_cinit_leaf(&mut self) -> Result<Expr, PErr> {
        let k = self.cinit_pos;
        self.cinit_pos += 1;
        match self.cinit_leaves.get(k).cloned() {
            Some(Ok(e)) => Ok(e),
            Some(Err(m)) => Err(self.err(m)),
            None => Err(self.err("internal error: initializer leaf")),
        }
    }

    fn cinit(
        &mut self,
        writes: &mut Writes,
        pos: i128,
        ty: &Type,
        init: &EInit,
    ) -> Result<(), PErr> {
        match (init, ty) {
            (EInit::Zero, Type::Int(..) | Type::Long(..) | Type::Float(..) | Type::Ptr(..)) => {
                let item = match ty {
                    Type::Float(FloatSize::F32, _) => InitData::F32(0),
                    Type::Float(FloatSize::F64, _) => InitData::F64(0),
                    _ => self.const_to_init(ty, Const::Int(BigInt::zero()))?,
                };
                write_item(writes, pos, item).map_err(|m| self.err(m))?;
                Ok(())
            }
            (EInit::Single(_), Type::Int(..) | Type::Long(..) | Type::Float(..) | Type::Ptr(..)) => {
                let e = self.next_cinit_leaf()?;
                let item = self.init_scalar(ty, &e).map_err(|m| self.err(m))?;
                write_item(writes, pos, item).map_err(|m| self.err(m))?;
                Ok(())
            }
            (EInit::Zero | EInit::Single(_), _) => {
                Err(self.err("a single expression cannot initialize this type"))
            }
            (EInit::Array(il), Type::Array(elt, n, _)) => {
                let esz = self.sizeof(elt)?;
                let n = n.to_i128().unwrap_or(0);
                for (k, i1) in il.iter().enumerate() {
                    if k as i128 >= n {
                        return Err(self.err("excess elements in array initializer"));
                    }
                    self.cinit(writes, pos + k as i128 * esz, elt, i1)?;
                }
                Ok(())
            }
            (EInit::Struct(il), Type::Struct(id, _)) => {
                let info = self
                    .composites
                    .get(id)
                    .cloned()
                    .ok_or_else(|| self.err("unknown struct or union"))?;
                // CInitData.members_layout: the non-padding members, in
                // declaration order, zipped with the initializer list
                let members: Vec<&Member> = info
                    .def
                    .members
                    .iter()
                    .filter(|m| !matches!(m, Member::Bitfield(n, ..) if n.is_empty()))
                    .collect();
                if il.len() > members.len() {
                    return Err(self.err("excess elements in struct initializer"));
                }
                for (m, (_, i1)) in members.iter().zip(il.iter()) {
                    self.cinit_member(writes, pos, &info, m, i1)?;
                }
                Ok(())
            }
            (EInit::Union(f, i1), Type::Union(id, _)) => {
                let info = self
                    .composites
                    .get(id)
                    .cloned()
                    .ok_or_else(|| self.err("unknown struct or union"))?;
                let m = info
                    .def
                    .members
                    .iter()
                    .find(|m| match m {
                        Member::Plain(n, _) | Member::Bitfield(n, ..) => n == f && !n.is_empty(),
                    })
                    .cloned()
                    .ok_or_else(|| self.err(format!("unknown union member {}", f)))?;
                self.cinit_member(writes, pos, &info, &m, i1)
            }
            _ => Err(self.err("initializer does not match the type of the object")),
        }
    }

    fn cinit_member(
        &mut self,
        writes: &mut Writes,
        pos: i128,
        info: &CompInfo,
        m: &Member,
        init: &EInit,
    ) -> Result<(), PErr> {
        let name = match m {
            Member::Plain(n, _) | Member::Bitfield(n, ..) => n.clone(),
        };
        let (_, delta, bf) = info
            .member(&name)
            .cloned()
            .ok_or_else(|| self.err("ill-formed struct or union"))?;
        match (m, bf) {
            (Member::Plain(_, mty), None) => self.cinit(writes, pos + delta, mty, init),
            (Member::Bitfield(..), Some((usz, _, bpos, width))) => {
                // converted as by assignment to the member (type_member)
                let v = match init {
                    EInit::Zero => BigInt::zero(),
                    EInit::Single(_) => {
                        let mty = info.member_type(&name).unwrap_or_else(t_int32);
                        let e = self.next_cinit_leaf()?;
                        let n = self.bitfield_value(&mty, &e).map_err(|m| self.err(m))?;
                        BigInt::from_u128(n as u128)
                    }
                    _ => return Err(self.err("ill-formed bit-field initializer")),
                };
                // CInitData.store_bitfield: read the carrier, insert the
                // bits, write the carrier back as one integer item
                let unit = intsize_bytes(usz);
                let ofs = pos + delta;
                let cur = read_carrier(writes, ofs, unit).map_err(|m| self.err(m))?;
                let mask = BigInt::one().shl(width as u32).sub(&BigInt::one());
                let keep = bitwise_and(&cur, &bitwise_not(&mask.shl(bpos as u32), unit));
                let bits = bitwise_and(&u_payload(&v, 32), &mask).shl(bpos as u32);
                let c2 = bitwise_or(&keep, &bits);
                let mut out = Vec::new();
                push_bf_unit(usz, Sign::Unsigned, unit, &c2, &mut out);
                for it in out {
                    write_item(writes, ofs, it).map_err(|m| self.err(m))?;
                }
                Ok(())
            }
            _ => Err(self.err("ill-formed struct layout")),
        }
    }

    // ---- Unblock.local_initializer: local initializers ------------------

    /// A resource bound: a local initializer becomes one assignment per
    /// scalar element of the object (`char a[1000000] = {0}` is a million
    /// statements), so the objects with more than
    /// `MAX_LOCAL_INIT_LEAVES` scalar elements are rejected before the
    /// expansion.  (The reference fails earlier: OCaml's stack overflows
    /// below a million elements with the default 8 MB stack.)
    pub fn check_local_init_size(&mut self, ty: &Type, init: &EInit) -> Result<(), PErr> {
        let n = self.init_leaves(ty, init, 0);
        if n > MAX_LOCAL_INIT_LEAVES {
            return Err(self.err(format!(
                "local initializer too large for this exporter ({} scalar elements, at most {})",
                n, MAX_LOCAL_INIT_LEAVES
            )));
        }
        Ok(())
    }

    /// The number of assignments `local_initializer` makes: every
    /// element of an array (the missing ones by default), every member
    /// of a struct, the initialized member of a union.
    fn init_leaves(&mut self, ty: &Type, init: &EInit, depth: u32) -> i128 {
        if depth > 64 {
            return 1;
        }
        match (init, ty) {
            (EInit::Array(il), Type::Array(el, n, _)) => {
                let sz = n.to_i128().unwrap_or(i128::MAX);
                let mut total = 0i128;
                for i in il.iter().take(sz.clamp(0, il.len() as i128) as usize) {
                    total = total.saturating_add(self.init_leaves(el, i, depth + 1));
                }
                let missing = sz.saturating_sub(il.len() as i128).max(0);
                if missing > 0 {
                    let per = match self.default_init(el) {
                        Ok(d) => self.init_leaves(el, &d, depth + 1),
                        Err(_) => 1,
                    };
                    total = total.saturating_add(per.saturating_mul(missing));
                }
                total
            }
            (EInit::Struct(fil), Type::Struct(id, _)) => {
                let fields = self.named_fields(id).unwrap_or_default();
                let mut total = 0i128;
                for (n, i1) in fil {
                    let fty = fields.iter().find(|f| &f.name == n).map(|f| f.ty.clone()).unwrap_or_else(t_int32);
                    total = total.saturating_add(self.init_leaves(&fty, i1, depth + 1));
                }
                total
            }
            (EInit::Union(n, i1), Type::Union(id, _)) => {
                let fields = self.named_fields(id).unwrap_or_default();
                let fty = fields.iter().find(|f| &f.name == n).map(|f| f.ty.clone()).unwrap_or_else(t_int32);
                self.init_leaves(&fty, i1, depth + 1)
            }
            _ => 1,
        }
    }

    /// The assignments initializing the local lvalue `path` with `init`
    /// (`Unblock.local_initializer`).
    pub fn local_initializer(
        &mut self,
        path: Expr,
        init: &EInit,
        out: &mut Vec<Stmt>,
    ) -> Result<(), PErr> {
        let ty = path.ty();
        match init {
            EInit::Zero => {
                let rhs = default_zero_expr(&ty);
                out.push(Stmt::Do(Expr::Assign(Box::new(path), Box::new(rhs), ty)));
                Ok(())
            }
            EInit::Single(raw) => {
                // Unblock.expand_init: a struct or union compound literal
                // that is a whole leaf is flattened
                if let Some(inner) = cl_flattened(raw) {
                    let inner = inner.clone();
                    return self.local_initializer(path, &inner, out);
                }
                // Ctyping.eassign's check_cast; Elab's initializer check
                let (rhs, et) = self.elab_full(raw)?;
                self.need_value(&rhs.ty(), "illegal cast")?;
                self.need_value(&et, "initializer has type 'void'")?;
                self.check_init_type(&et, &ty)?;
                out.push(Stmt::Do(Expr::Assign(Box::new(path), Box::new(rhs), ty)));
                Ok(())
            }
            EInit::Array(il) => {
                let (el, sz) = match &ty {
                    Type::Array(el, n, _) => ((**el).clone(), n.to_i128().unwrap_or(0)),
                    _ => return Err(self.err("wrong type for array initializer")),
                };
                for pos in 0..sz {
                    let i1 = match il.get(pos as usize) {
                        Some(i) => i.clone(),
                        None => self.default_init(&el)?,
                    };
                    let bt = path.ty();
                    let idx = Expr::Val(Value::Int(BigInt::from_i128(pos)), t_int32());
                    let elem = Expr::Deref(
                        Box::new(Expr::BinOp(
                            BinOp::Add,
                            Box::new(Expr::ValOf(Box::new(path.clone()), bt)),
                            Box::new(idx),
                            Type::Ptr(Box::new(el.clone()), Attr::none()),
                        )),
                        el.clone(),
                    );
                    self.local_initializer(elem, &i1, out)?;
                }
                Ok(())
            }
            EInit::Struct(fil) => {
                let id = match &ty {
                    Type::Struct(id, _) => id.clone(),
                    _ => return Err(self.err("wrong type for struct initializer")),
                };
                let fields = self.named_fields(&id)?;
                for (n, i1) in fil {
                    let fty = fields
                        .iter()
                        .find(|f| &f.name == n)
                        .map(|f| f.ty.clone())
                        .unwrap_or_else(t_int32);
                    let fb = self.field_path(&path, &id, n, &fty);
                    self.local_initializer(fb, i1, out)?;
                }
                Ok(())
            }
            EInit::Union(n, i1) => {
                let id = match &ty {
                    Type::Union(id, _) => id.clone(),
                    _ => return Err(self.err("wrong type for union initializer")),
                };
                let fields = self.named_fields(&id)?;
                let fty = fields
                    .iter()
                    .find(|f| &f.name == n)
                    .map(|f| f.ty.clone())
                    .unwrap_or_else(t_int32);
                let fb = self.field_path(&path, &id, n, &fty);
                self.local_initializer(fb, i1, out)
            }
        }
    }

    /// `path.name` (C2C: `Ctyping.efield` over the value of `path`).
    fn field_path(&self, path: &Expr, id: &str, name: &str, decl_ty: &Type) -> Expr {
        let bt = path.ty();
        // the member's type as an lvalue (a bit-field reads back with
        // Ctypes.type_member), with the composite's qualifiers added
        let mty = self
            .composites
            .get(id)
            .and_then(|i| i.member_type(name))
            .unwrap_or_else(|| decl_ty.clone());
        let mty = member_access_type(&bt, &mty);
        Expr::Field(Box::new(Expr::ValOf(Box::new(path.clone()), bt)), name.to_string(), mty)
    }
}

/// See `Parser::check_local_init_size`.
pub const MAX_LOCAL_INIT_LEAVES: i128 = 1 << 20;

/// The scalar leaf of `Cutil.default_init` as C2C converts it:
/// `intconst 0 IInt`, `floatconst0` (a `double`) or `nullconst`
/// (`(void *) 0`).
fn default_zero_expr(ty: &Type) -> Expr {
    match ty {
        Type::Float(..) => Expr::Val(Value::Float(0), t_double()),
        Type::Ptr(..) => Expr::Cast(
            Box::new(Expr::Val(Value::Int(BigInt::zero()), t_int32())),
            Type::Ptr(Box::new(Type::Void(VQ::default())), Attr::none()),
        ),
        _ => Expr::Val(Value::Int(BigInt::zero()), t_int32()),
    }
}

struct InitCx {
    root: String,
    top_unsized: bool,
}

fn bitwise_and(a: &BigInt, b: &BigInt) -> BigInt {
    bitop(a, b, |x, y| x & y)
}

fn bitwise_or(a: &BigInt, b: &BigInt) -> BigInt {
    bitop(a, b, |x, y| x | y)
}

/// The complement of `a` within a carrier of `unit` bytes.
fn bitwise_not(a: &BigInt, unit: i128) -> BigInt {
    let all = BigInt::one().shl((8 * unit) as u32).sub(&BigInt::one());
    bitop(&all, a, |x, y| x & !y)
}

fn bitop(a: &BigInt, b: &BigInt, f: impl Fn(u64, u64) -> u64) -> BigInt {
    let x = u_payload(a, 64).to_u128().unwrap_or(0) as u64;
    let y = u_payload(b, 64).to_u128().unwrap_or(0) as u64;
    BigInt::from_i128(f(x, y) as i128)
}

// ---- Unblock: compound literals ------------------------------------------

/// The compound literals of one full expression or one local
/// declaration (Unblock: one `expand_expr` at statement level, one
/// `process_decl`): the creation rank of each (by number,
/// `cl_order_raw`), and the locals made for them.
#[derive(Default)]
pub struct ClSess {
    pub rank: std::collections::HashMap<usize, usize>,
    pub created: Vec<(usize, String, Type, usize)>,
}

/// The compound literals of `r` in the order Unblock creates them
/// (`expand_expr`: an initializer's literals before the literal itself,
/// operands left to right, but the arms of a conditional and the
/// arguments of a call before the condition and the callee: OCaml
/// evaluates constructor arguments right to left).  `sizeof` operands
/// are types after Elab.
pub fn cl_order_raw(r: &Raw, out: &mut Vec<usize>) {
    match r {
        Raw::BadStr(_) | Raw::Ident(..) | Raw::Int(..) | Raw::Float(..) | Raw::Char(..) | Raw::Str(_) | Raw::WideStr(..) => {}
        Raw::SizeofTy(_) | Raw::SizeofEx(_) | Raw::AlignofTy(_) => {}
        Raw::Unary(_, e) | Raw::Post(_, e) | Raw::Cast(_, e) | Raw::Member(e, _, _) => cl_order_raw(e, out),
        Raw::Bin(_, a, b) | Raw::Assign(_, a, b) | Raw::Index(a, b) | Raw::Comma(a, b) => {
            cl_order_raw(a, out);
            cl_order_raw(b, out);
        }
        Raw::Tern(c, a, b) => {
            cl_order_raw(b, out);
            cl_order_raw(a, out);
            cl_order_raw(c, out);
        }
        Raw::Call(f, args) => {
            for a in args {
                cl_order_raw(a, out);
            }
            cl_order_raw(f, out);
        }
        Raw::Compound(_, init, uid) => {
            cl_order_init(init, out);
            out.push(*uid);
        }
    }
}

/// `expand_init`: the leaves in order; a leaf that is a compound literal
/// of struct or union type is flattened (its initializer replaces it).
pub fn cl_order_init(i: &EInit, out: &mut Vec<usize>) {
    match i {
        EInit::Zero => {}
        EInit::Single(raw) => match cl_flattened(raw) {
            Some(inner) => cl_order_init(inner, out),
            None => cl_order_raw(raw, out),
        },
        EInit::Array(il) => il.iter().for_each(|i| cl_order_init(i, out)),
        EInit::Struct(fl) => fl.iter().for_each(|(_, i)| cl_order_init(i, out)),
        EInit::Union(_, i) => cl_order_init(i, out),
    }
}

/// Unblock.expand_init's flattening: a leaf `Init_single (ECompound(_,
/// Init_struct | Init_union))` is its initializer.
pub fn cl_flattened(raw: &Raw) -> Option<&EInit> {
    match strip_paren(raw) {
        Raw::Compound(_, inner, _) if matches!(**inner, EInit::Struct(..) | EInit::Union(..)) => Some(inner),
        _ => None,
    }
}

/// `Cutil.ecomma`: `e1, e2`, re-associated to the left.
pub fn ecomma(e1: Expr, e2: Expr) -> Expr {
    match e2 {
        Expr::Comma(a, b, _) => ecomma(ecomma(e1, *a), *b),
        e2 => {
            let t = e2.ty();
            Expr::Comma(Box::new(e1), Box::new(e2), t)
        }
    }
}

/// `Cutil.ecommalist`.
fn ecommalist(l: Vec<Expr>, e: Expr) -> Expr {
    let mut it = l.into_iter();
    match it.next() {
        None => e,
        Some(e1) => ecomma(it.fold(e1, ecomma), e),
    }
}

/// `Unblock.remove_const`: the top-level `const`, also on array
/// element types.
fn remove_const(t: &Type) -> Type {
    match t {
        Type::Array(el, n, a) => Type::Array(Box::new(remove_const(el)), n.clone(), Attr { konst: false, ..a.clone() }),
        t => {
            let mut a = t.attr();
            a.konst = false;
            t.with_attr(a)
        }
    }
}

/// The end of an `expand_expr`: the assignments of the frame, those of
/// the literal created last first (`inits := l @ !inits`), before `e`.
fn cl_wrap(mut frame: Vec<(usize, Vec<Expr>)>, e: Expr) -> Expr {
    if frame.is_empty() {
        return e;
    }
    frame.sort_by_key(|(r, _)| *r);
    let mut inits: Vec<Expr> = Vec::new();
    for (_, l) in frame {
        let mut l = l;
        l.extend(inits);
        inits = l;
    }
    ecommalist(inits, e)
}

impl Parser {
    /// `( type-name ) { initializer-list }` after the `)` (Elab.ml
    /// 2072-2079).
    pub fn parse_compound_literal(&mut self, ty: Type) -> Result<Raw, PErr> {
        let init = self.parse_initializer()?;
        if !matches!(ty, Type::Array(..)) && !self.is_complete(&ty) {
            return Err(self.err("ill-formed compound literal with incomplete type"));
        }
        let no_size = ty.is_unsized_array();
        let (ty2, ei) = self.elab_initializer("<compound literal>", &ty, no_size, &init)?;
        self.cl_uid += 1;
        Ok(Raw::Compound(ty2, Box::new(ei), self.cl_uid))
    }

    /// Are compound literals made into variables here (a real
    /// elaboration inside a function body)?
    fn cl_active(&self) -> bool {
        self.cl_sess.is_some() && !self.elab_typing && self.sizeof_depth == 0
    }

    /// The compound literal `(ty){init}` number `uid` as an lvalue:
    /// the static global made for it (global and static initializers),
    /// or a fresh local `__compound` of type `remove_const ty`,
    /// initialized by assignments recorded in the current frame
    /// (`process_compound_literal`).  When only typed, a placeholder.
    pub fn cl_lvalue(&mut self, ty: &Type, init: &EInit, uid: usize) -> Result<Expr, PErr> {
        if let Some((n, t)) = self.cl_globals.get(&uid) {
            return Ok(Expr::Var(n.clone(), t.clone()));
        }
        if !self.cl_active() {
            return Ok(Expr::Var(String::new(), ty.clone()));
        }
        let ty2 = remove_const(ty);
        let id = self.new_id("__compound");
        let name = id_str(id);
        let mut stmts = Vec::new();
        self.check_local_init_size(&ty2, init)?;
        self.local_initializer(Expr::Var(name.clone(), ty2.clone()), init, &mut stmts)?;
        let mut l = Vec::new();
        for s in stmts {
            match s {
                Stmt::Do(e) => l.push(e),
                _ => return Err(self.err("internal error: compound literal initializer")),
            }
        }
        let sess = self.cl_sess.as_mut().unwrap();
        let rank = sess.rank.get(&uid).copied().unwrap_or(usize::MAX / 2 + sess.created.len());
        sess.created.push((rank, name.clone(), ty2, id));
        match self.cl_frames.last_mut() {
            Some(f) => f.push((rank, l)),
            None => return Err(self.err("internal error: compound literal outside an expression")),
        }
        Ok(Expr::Var(name, ty.clone()))
    }

    /// `expand_expr` of `r` (a full expression, the second operand of
    /// `,`, `&&`, `||`, an arm of a conditional): the assignments of the
    /// compound literals made inside go just before it.
    pub fn cl_framed(&mut self, r: &Raw) -> Result<Expr, PErr> {
        if !self.cl_active() {
            return self.elab_rvalue(r);
        }
        self.cl_frames.push(Vec::new());
        let e = self.elab_rvalue(r);
        let f = self.cl_frames.pop().unwrap();
        Ok(cl_wrap(f, e?))
    }

    /// Start the compound-literal session of a full expression or
    /// declaration whose literals are created in the order `order`;
    /// returns whether one was started (none inside another, nor
    /// outside a real elaboration).
    pub fn cl_begin(&mut self, order: Vec<usize>) -> bool {
        if self.cl_sess.is_some() || self.elab_typing || self.sizeof_depth > 0 {
            return false;
        }
        let rank = order.into_iter().enumerate().map(|(i, u)| (u, i)).collect();
        self.cl_sess = Some(ClSess { rank, created: Vec::new() });
        true
    }

    /// End the session: its locals, the one created last first
    /// (`local_variables` is built by prepending, and `fd_locals` takes
    /// it as is), at index `at` of the function's locals (before the
    /// declared variable) or at the end.
    pub fn cl_end(&mut self, at: Option<usize>) {
        let Some(sess) = self.cl_sess.take() else { return };
        let mut created = sess.created;
        created.sort_by_key(|(r, _, _, _)| std::cmp::Reverse(*r));
        let mut k = at.unwrap_or(self.cur_vars.len());
        for (_, name, ty, id) in created {
            self.cur_vars.insert(k, (name, ty));
            let kid = k.min(self.cur_var_ids.len());
            self.cur_var_ids.insert(kid, id);
            k += 1;
        }
    }

    /// `expand_init false` of a global or static initializer: each
    /// compound literal becomes a static global `__compound` with its
    /// own (expanded) initializer, created innermost first, returned in
    /// `out` in creation order (Unblock.unblock_decl puts them before the
    /// variable); struct and union literals that are whole leaves are
    /// flattened.
    pub fn cl_expand_global(&mut self, init: &EInit, out: &mut Vec<(usize, Glob)>) -> Result<EInit, PErr> {
        Ok(match init {
            EInit::Zero => EInit::Zero,
            EInit::Single(raw) => match cl_flattened(raw) {
                Some(inner) => {
                    let inner = inner.clone();
                    self.cl_expand_global(&inner, out)?
                }
                None => {
                    self.cl_globals_in(raw, out)?;
                    EInit::Single(raw.clone())
                }
            },
            EInit::Array(il) => {
                let mut v = Vec::new();
                for i in il {
                    v.push(self.cl_expand_global(i, out)?);
                }
                EInit::Array(v)
            }
            EInit::Struct(fl) => {
                let mut v = Vec::new();
                for (n, i) in fl {
                    v.push((n.clone(), self.cl_expand_global(i, out)?));
                }
                EInit::Struct(v)
            }
            EInit::Union(n, i) => EInit::Union(n.clone(), Box::new(self.cl_expand_global(i, out)?)),
        })
    }

    fn cl_globals_in(&mut self, r: &Raw, out: &mut Vec<(usize, Glob)>) -> Result<(), PErr> {
        let mut order = Vec::new();
        cl_order_raw(r, &mut order);
        if order.is_empty() {
            return Ok(());
        }
        let mut lits: std::collections::HashMap<usize, (Type, EInit)> = std::collections::HashMap::new();
        fn collect(r: &Raw, m: &mut std::collections::HashMap<usize, (Type, EInit)>) {
            match r {
                Raw::BadStr(_) | Raw::Ident(..) | Raw::Int(..) | Raw::Float(..) | Raw::Char(..) | Raw::Str(_) | Raw::WideStr(..) => {}
                Raw::SizeofTy(_) | Raw::SizeofEx(_) | Raw::AlignofTy(_) => {}
                Raw::Unary(_, e) | Raw::Post(_, e) | Raw::Cast(_, e) | Raw::Member(e, _, _) => collect(e, m),
                Raw::Bin(_, a, b) | Raw::Assign(_, a, b) | Raw::Index(a, b) | Raw::Comma(a, b) | Raw::Tern(_, a, b) => {
                    if let Raw::Tern(c, _, _) = r {
                        collect(c, m);
                    }
                    collect(a, m);
                    collect(b, m);
                }
                Raw::Call(f, args) => {
                    collect(f, m);
                    args.iter().for_each(|a| collect(a, m));
                }
                Raw::Compound(t, i, u) => {
                    m.insert(*u, (t.clone(), (**i).clone()));
                }
            }
        }
        collect(r, &mut lits);
        // the literals of `r` itself (not those inside their initializers,
        // created by the recursive expansion), in creation order
        for uid in order {
            let Some((ty, init)) = lits.remove(&uid) else { continue };
            let ei = self.cl_expand_global(&init, out)?;
            let id = self.new_id("__compound");
            let name = id_str(id);
            self.record_static_init(&name, &ei)?;
            let readonly = Self::decl_readonly(&ty);
            out.push((
                id,
                Glob {
                    name: name.clone(),
                    ty: ty.clone(),
                    storage: Storage::Static,
                    kind: GlobKind::Var(Some(ei), ty.clone()),
                    inline: false,
                    line: self.toks[self.pos.min(self.toks.len() - 1)].1,
                    readonly,
                },
            ));
            self.cl_globals.insert(uid, (name, ty));
        }
        Ok(())
    }
}
