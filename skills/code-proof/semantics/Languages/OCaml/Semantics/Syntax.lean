-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

module

public import OCaml.Semantics.Value

@[expose] public section

namespace OCaml
inductive Pat where
  | any
  | var (id : Nat)
  | int (z : Int)
  | bool (b : Bool)
  | unit | nil | none
  | cons (head tail : Pat)
  | some (p : Pat)
  | tuple (ps : List Pat)
  | exc (name : String) (ps : List Pat)
  /-- A constant constructor of an enum. -/
  | ctor (name : String)
  /-- An or-pattern of binder-free alternatives (constants, constant constructors). -/
  | or (ps : List Pat)
  /-- `p as x` (heap slice): binds the whole value to `x` as well. -/
  | alias (p : Pat) (x : Nat)
  deriving Repr, Inhabited
inductive Prim where
  | add | sub | mul | div | mod | neg | abs
  | eq | ne | lt | le | gt | ge | min | max | not
  | length | append | rev | hd | tl | nth | fst | snd
  | compare | pred | succ
  /-- Shifts by an amount in [0, 62] (the frontend admits literal amounts only) and
  bitwise and/or, on the 63-bit two's complement representation. -/
  | lsl | lsr | land | lor
  /-- `%identity` between int and bool-free representations the frontend admits:
  `int array -> int iarray`, `int -> int`. -/
  | ident
  /-- `bool -> int` (`%identity` on bool: false = 0, true = 1). -/
  | boolToInt
  /-- `a.(i)` / `a.:(i)` on a read-only int array: Invalid_argument "index out of bounds"
  when i is outside [0, length). -/
  | get
  /-- `Printf.sprintf` / `string_of_int`: a string the slice never inspects (hidden). -/
  | hiddenStr
  /-- `ignore v`: unit. -/
  | ignore
  /-- `a == b` / `a != b` (heap slice): physical equality on heap locations (mutable
  records, refs) and on immediate values (int, bool, unit, constant constructors), the only
  types the frontend admits it on. -/
  | physEq | physNe
  /-- Strings slice (`--strings`). `%string_length`; `%string_safe_get` (Invalid_argument
  "index out of bounds" outside [0, length)); `%string_unsafe_get` (outside: a stuck run, the
  native code reads out of bounds). -/
  | strLength | strGet | strUnsafeGet
  /-- `caml_create_bytes` (`Bytes.create n`): a new buffer of `n` unwritten bytes; Invalid_argument
  "Bytes.create" when `n < 0` or `n > Sys.max_string_length`. `%bytes_length`, `%bytes_safe_get`
  / `%bytes_unsafe_get`, `%bytes_safe_set` / `%bytes_unsafe_set` (safe: Invalid_argument "index out
  of bounds"; unsafe: a stuck run outside the buffer). -/
  | bytesCreate | bytesLength | bytesGet | bytesUnsafeGet | bytesSet | bytesUnsafeSet
  /-- `caml_blit_string src srcoff dst dstoff len` (no bounds checks in the runtime: a stuck run
  outside either). -/
  | blitString
  /-- `%bytes_to_string` (`Bytes.unsafe_to_string`): the buffer's bytes as a string, the buffer
  frozen (every later access stuck); a stuck run if a byte is unwritten. -/
  | bytesToString
  /-- `caml_make_vect n v` (`Array.make`): a new array block of `n` copies of `v`; Invalid_argument
  "Array.make" when `n < 0` or `n > Sys.max_array_length`. `%array_length`, `%array_unsafe_get`,
  `%array_unsafe_set` (outside: a stuck run), `%array_safe_set` (Invalid_argument "index out of
  bounds"); `%array_safe_get` on an array block is `.get`. -/
  | makeVect | arrLength | arrUnsafeGet | arrUnsafeSet | arrSet
  /-- `%identity : int -> char` (`Char.unsafe_chr`): an int outside [0, 256) is no char, a
  stuck run. (`char -> int` is `.ident`.) -/
  | unsafeChr
  /-- `caml_csel_value b x y` (Base's `Bool0.select`): `x` if `b`, else `y`. -/
  | select
  /-- Sort slice (`--sort`): `caml_array_blit src so dst do len` (Stdlib's `Array.unsafe_blit`,
  no runtime checks): `len` elements of `src` from `so` into `dst` from `do`, as if read first
  (overlapping ranges of one array behave as memmove); any part outside either array or a
  negative length is a stuck run. (`.compare` on strings is `caml_string_compare`.) -/
  | arrBlit
  /-- Intconv slice (`--intconv`; boxed integers as `.int` of their width `n`, 32 or 64; 63 is
  OCaml's `int`). `sext n`: the value wrapped into `n` bits (`%int32_of_int`, `%int64_to_int`,
  `%int64_to_int32`, ...; widenings are `.ident`). `addN`/`subN`/`mulN`/`negN`: wrapping
  arithmetic (`%int32_add`, ...). `landN`/`lorN`/`lxorN`: bitwise on the `n`-bit two's
  complement. `lslN`/`lsrN`/`asrN`: shifts by an amount in [0, n) (outside: a stuck run, the
  result is unspecified in OCaml and the hardware masks the amount). -/
  | sext (n : Nat)
  | addN (n : Nat) | subN (n : Nat) | mulN (n : Nat) | negN (n : Nat)
  | landN (n : Nat) | lorN (n : Nat) | lxorN (n : Nat)
  | lslN (n : Nat) | lsrN (n : Nat) | asrN (n : Nat)
  /-- `caml_format_int` (n = 63), `caml_int32_format` (32), `caml_int64_format` and
  `caml_nativeint_format` (64) with the format `"%d"` (signed decimal) or `"%x"` (also with the size
  letter `l`, `L`, `n`, which the runtime's parse_format drops; lowercase hexadecimal of the
  `n`-bit two's complement, `caml_format_int` using `Unsigned_long_val`, the 63-bit pattern).
  Any other format is a stuck run (outside the slice). Also `Printf.sprintf` of a literal
  format that is exactly one such conversion (CamlinternalFormat's convert_int/convert_int32/...
  call these primitives with that format: a library model, TRUST). -/
  | format (n : Nat)
  /-- `caml_int_of_string` (n = 63), `caml_int32_of_string` (32), `caml_int64_of_string` and
  `caml_nativeint_of_string` (64): the runtime's parse_intnat (ints.c), `parseIntnat`; Failure
  (message hidden) when it fails. -/
  | parseInt (n : Nat)
  /-- `Scanf.sscanf s "%x" Fn.id` (n = 63), `"%lx"` (32), `"%Lx"` and `"%nx"` (64): a library
  model of Stdlib's Scanf on the domain the slice reaches, a non-empty string of hexadecimal
  digits: its value modulo 2^n when below 2^n, else Scan_failure (message hidden: scanf's
  token_int fails in `int_of_string ("0x" ^ token)`). Any other string is a stuck run. -/
  | scanHex (n : Nat)
  /-- Base's clz stubs (int_math_stubs.c): `Base_int_math_int_clz` on the tagged 63-bit int
  (n = 63: `__builtin_clzll(2x+1)`, total), `Base_int_math_int32_clz` (32),
  `Base_int_math_int64_clz` / `Base_int_math_nativeint_clz` (64): the leading zero bits; at 0
  a stuck run (`__builtin_clz(0)` is undefined behaviour). -/
  | clz (n : Nat)
  /-- `caml_lex_engine tbl state lexbuf` (runtime/lexing.c), on a lexing table (an immutable
  record: a tuple of strings) and a `Lexing.lexbuf` (a mutable record: a heap block of 12
  fields whose second is the `bytes` buffer): `lexEngine`. -/
  | lexEngine
  /-- `caml_blit_bytes src so dst do len` (Bytes.unsafe_blit): memmove between byte buffers;
  any part outside either, a negative length or a frozen byte is a stuck run. -/
  | blitBytes
  deriving Repr, Inhabited
mutual
inductive Expr where
  | const (v : Val)
  | var (id : Nat)
  | prim (op : Prim) (args : List Expr)
  | call (name : String) (args : List Expr)
  /-- Full application of a function value (`.fn`, `.closure`), e.g. a parameter. -/
  | callVal (f : Expr) (args : List Expr)
  /-- A closure value of `name` over the values of `pre` and `post` (`Val.closure`). -/
  | closure (name : String) (pre post : List Expr)
  | cons (a b : Expr)
  | some (a : Expr)
  | tuple (args : List Expr)
  | ite (c a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | seq (a b : Expr)
  | letIn (p : Pat) (a b : Expr)
  | matchWith (a : Expr) (cases : List Case)
  | tryWith (a : Expr) (cases : List Case)
  | raise (name : String) (args : List Expr)
  /-- `assert c`: Assert_failure (file, line, column) when `c` is false. -/
  | assert (c : Expr) (file : String) (line col : Int)
  /-- A mutable record or `ref` (heap slice): the fields are evaluated right to left
  (`evalList`), then a new block holding them is allocated; the value is its location. -/
  | alloc (fields : List Expr)
  /-- `let rec x = { ... } in body` (heap slice): a block is allocated first, the fields are
  evaluated with `x` bound to its location (they may name `x`), then stored in it. -/
  | allocRec (x : Nat) (fields : List Expr) (body : Expr)
  /-- `e.f` on a mutable record or `!r`: field `i` of the block `e` names. -/
  | field (e : Expr) (i : Nat)
  /-- `e.f <- v` or `r := v`: `v` is evaluated first, then `e` (the pinned compiler's
  right-to-left order), then field `i` of the block is overwritten; the value is `()`. -/
  | setField (e : Expr) (i : Nat) (v : Expr)
  /-- `raise e` for an exception value `e` (`Val.exn`). -/
  | raiseVal (e : Expr)
  /-- `match a with cs | exception ecs` (heap slice): a value of `a` is matched by `cs`, an
  exception raised by `a` by `ecs` (unmatched: re-raised); `cs`'s bodies are not under the
  handler. -/
  | matchExc (a : Expr) (cs ecs : List Case)
  /-- A top-level value (heap slice): its value, computed once when the program starts
  (`Program.inits`, in order). -/
  | global (name : String)
  /-- `while c do b done` (strings slice): `c`, then, while it is true, `b` and again. -/
  | whileLoop (c b : Expr)
  /-- `for x = lo to hi do b done` (`up`) or `downto` (strings slice): `lo` then `hi` are
  evaluated once (the pinned compiler's order), then `b` runs with `x` bound to each value
  from `lo` to `hi` (inclusive; none when the range is empty). The value is `()`. -/
  | forLoop (x : Nat) (lo hi : Expr) (up : Bool) (b : Expr)
  deriving Repr, Inhabited
inductive Case where
  | mk (pat : Pat) (guard body : Expr)
  deriving Repr, Inhabited
end
structure Func where
  name : String
  params : List Pat
  types : List Ty
  ret : Ty
  body : Expr
  deriving Repr, Inhabited
structure Program where
  funcs : List Func
  /-- The call-depth bound (`callDepthLimit` when `none`, the bound every conformance
  test runs at). A translation may run at a larger bound when
  evidence shows the real code runs that deep without overflow (README, Limits). -/
  depthLimit : Option Nat := none
  /-- Top-level values (heap slice), evaluated once and in order before the called
  function (`run`); `Expr.global` reads them. -/
  inits : List (String × Expr) := []
  deriving Repr, Inhabited
def Program.lookup (p : Program) (f : String) : Option Func := p.funcs.find? (·.name == f)
end OCaml
