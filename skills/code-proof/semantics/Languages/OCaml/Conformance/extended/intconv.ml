(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
(* lhl-strings
*)
(* lhl-sort
*)
(* lhl-intconv
*)
(* --intconv (Base's int_conversions.ml): int32/int64/nativeint as .int of their width, their
   conversions, wrapping arithmetic, bitwise operations and shifts by computed amounts,
   ordering, compare and equality on them, their literals; caml_format_int /
   caml_int32_format / caml_int64_format / caml_nativeint_format with %d and %x;
   caml_int_of_string / caml_int32_of_string / caml_int64_of_string /
   caml_nativeint_of_string (parse_intnat: signs, the 0x/0o/0b/0u prefixes, underscores,
   ranges, embedded NUL); Printf.sprintf of one integer conversion; Scanf.sscanf "%x"
   (and %lx %Lx %nx) Fn.id on hexadecimal digit strings, including the Scan_failure of an
   out-of-range value. Cases generated once (seed 7) and checked in. *)
external i32_of_int : int -> int32 = "%int32_of_int"
external i32_to_int : int32 -> int = "%int32_to_int"
external i64_of_int : int -> int64 = "%int64_of_int"
external i64_to_int : int64 -> int = "%int64_to_int"
external i64_of_i32 : int32 -> int64 = "%int64_of_int32"
external i64_to_i32 : int64 -> int32 = "%int64_to_int32"
external n_of_int : int -> nativeint = "%nativeint_of_int"
external n_to_int : nativeint -> int = "%nativeint_to_int"
external n_of_i32 : int32 -> nativeint = "%nativeint_of_int32"
external n_to_i32 : nativeint -> int32 = "%nativeint_to_int32"
external i64_of_n : nativeint -> int64 = "%int64_of_nativeint"
external i64_to_n : int64 -> nativeint = "%int64_to_nativeint"
external i64_add : int64 -> int64 -> int64 = "%int64_add"
external i64_sub : int64 -> int64 -> int64 = "%int64_sub"
external i64_mul : int64 -> int64 -> int64 = "%int64_mul"
external i64_neg : int64 -> int64 = "%int64_neg"
external i64_and : int64 -> int64 -> int64 = "%int64_and"
external i64_or : int64 -> int64 -> int64 = "%int64_or"
external i64_xor : int64 -> int64 -> int64 = "%int64_xor"
external i64_lsl : int64 -> int -> int64 = "%int64_lsl"
external i64_lsr : int64 -> int -> int64 = "%int64_lsr"
external i64_asr : int64 -> int -> int64 = "%int64_asr"
external i32_add : int32 -> int32 -> int32 = "%int32_add"
external i32_sub : int32 -> int32 -> int32 = "%int32_sub"
external i32_mul : int32 -> int32 -> int32 = "%int32_mul"
external i32_neg : int32 -> int32 = "%int32_neg"
external i32_and : int32 -> int32 -> int32 = "%int32_and"
external i32_or : int32 -> int32 -> int32 = "%int32_or"
external i32_xor : int32 -> int32 -> int32 = "%int32_xor"
external i32_lsl : int32 -> int -> int32 = "%int32_lsl"
external i32_lsr : int32 -> int -> int32 = "%int32_lsr"
external i32_asr : int32 -> int -> int32 = "%int32_asr"
external n_add : nativeint -> nativeint -> nativeint = "%nativeint_add"
external n_sub : nativeint -> nativeint -> nativeint = "%nativeint_sub"
external n_mul : nativeint -> nativeint -> nativeint = "%nativeint_mul"
external n_neg : nativeint -> nativeint = "%nativeint_neg"
external n_and : nativeint -> nativeint -> nativeint = "%nativeint_and"
external n_or : nativeint -> nativeint -> nativeint = "%nativeint_or"
external n_xor : nativeint -> nativeint -> nativeint = "%nativeint_xor"
external n_lsl : nativeint -> int -> nativeint = "%nativeint_lsl"
external n_lsr : nativeint -> int -> nativeint = "%nativeint_lsr"
external n_asr : nativeint -> int -> nativeint = "%nativeint_asr"
external int_lsl : int -> int -> int = "%lslint"
external int_lsr : int -> int -> int = "%lsrint"
external fmt_int : string -> int -> string = "caml_format_int"
external fmt_i32 : string -> int32 -> string = "caml_int32_format"
external fmt_i64 : string -> int64 -> string = "caml_int64_format"
external fmt_n : string -> nativeint -> string = "caml_nativeint_format"
external int_of_string : string -> int = "caml_int_of_string"
external i32_of_string : string -> int32 = "caml_int32_of_string"
external i64_of_string : string -> int64 = "caml_int64_of_string"
external n_of_string : string -> nativeint = "caml_nativeint_of_string"
external lt32 : int32 -> int32 -> bool = "%lessthan"
external le32 : int32 -> int32 -> bool = "%lessequal"
external cmp32 : int32 -> int32 -> int = "%compare"
external eq32 : int32 -> int32 -> bool = "%equal"
external lt64 : int64 -> int64 -> bool = "%lessthan"
external ge64 : int64 -> int64 -> bool = "%greaterequal"
external cmp64 : int64 -> int64 -> int = "%compare"
external eq64 : int64 -> int64 -> bool = "%equal"
external id : 'a -> 'a = "%identity"
let mk64 (hi : int) (lo : int) : int64 = i64_or (i64_lsl (i64_of_int hi) 32) (i64_and (i64_of_int lo) 0xffffffffL)
let i32 (x : int) : int = i32_to_int (i32_of_int x)
let int_fmt_d (x : int) : string = fmt_int "%d" x
let int_fmt_x (x : int) : string = fmt_int "%x" x
let i32_fmt_d (x : int) : string = fmt_i32 "%d" (i32_of_int x)
let i32_fmt_x (x : int) : string = fmt_i32 "%x" (i32_of_int x)
let spx (x : int) : string = Stdlib.Printf.sprintf "%x" x
let spd (x : int) : string = Stdlib.Printf.sprintf "%d" x
let sp32x (x : int) : string = Stdlib.Printf.sprintf "%lx" (i32_of_int x)
let sp32d (x : int) : string = Stdlib.Printf.sprintf "%ld" (i32_of_int x)
let s64 (hi : int) (lo : int) : string = fmt_i64 "%d" (mk64 hi lo)
let x64 (hi : int) (lo : int) : string = fmt_i64 "%x" (mk64 hi lo)
let to_int64 (hi : int) (lo : int) : int = i64_to_int (mk64 hi lo)
let to_i32_of64 (hi : int) (lo : int) : int = i32_to_int (i64_to_i32 (mk64 hi lo))
let n_round (hi : int) (lo : int) : int * int * string =
  let n = i64_to_n (mk64 hi lo) in
  (n_to_int n, i32_to_int (n_to_i32 n), fmt_i64 "%d" (i64_of_n n))
let n_fmt (hi : int) (lo : int) : string * string = (fmt_n "%d" (i64_to_n (mk64 hi lo)), fmt_n "%x" (i64_to_n (mk64 hi lo)))
let sp64x (hi : int) (lo : int) : string = Stdlib.Printf.sprintf "%Lx" (mk64 hi lo)
let sp64d (hi : int) (lo : int) : string = Stdlib.Printf.sprintf "%Ld" (mk64 hi lo)
let spnx (hi : int) (lo : int) : string = Stdlib.Printf.sprintf "%nx" (i64_to_n (mk64 hi lo))
let i32_ops (a : int) (b : int) : int list =
  let x = i32_of_int a and y = i32_of_int b in
  [i32_to_int (i32_add x y); i32_to_int (i32_sub x y); i32_to_int (i32_mul x y); i32_to_int (i32_neg x);
   i32_to_int (i32_and x y); i32_to_int (i32_or x y); i32_to_int (i32_xor x y); i32_to_int (n_to_i32 (n_of_i32 x));
   i64_to_int (i64_of_i32 x)]
let i64_ops (a : int) (b : int) (c : int) (d : int) : string list =
  let x = mk64 a b and y = mk64 c d in
  [fmt_i64 "%d" (i64_add x y); fmt_i64 "%d" (i64_sub x y); fmt_i64 "%d" (i64_mul x y); fmt_i64 "%d" (i64_neg x);
   fmt_i64 "%x" (i64_and x y); fmt_i64 "%x" (i64_or x y); fmt_i64 "%x" (i64_xor x y)]
let n_ops (a : int) (b : int) (c : int) (d : int) : string list =
  let x = i64_to_n (mk64 a b) and y = i64_to_n (mk64 c d) in
  [fmt_n "%d" (n_add x y); fmt_n "%d" (n_sub x y); fmt_n "%d" (n_mul x y); fmt_n "%d" (n_neg x);
   fmt_n "%x" (n_and x y); fmt_n "%x" (n_or x y); fmt_n "%x" (n_xor x y); fmt_int "%d" (n_to_int (n_of_int a))]
let shift64 (hi : int) (lo : int) (k : int) : string list =
  let x = mk64 hi lo in
  let a = i64_lsl x k in let b = i64_lsr x k in let c = i64_asr x k in [fmt_i64 "%d" a; fmt_i64 "%d" b; fmt_i64 "%d" c]
let shiftn (hi : int) (lo : int) (k : int) : string list =
  let x = i64_to_n (mk64 hi lo) in
  let a = n_lsl x k in let b = n_lsr x k in let c = n_asr x k in [fmt_n "%d" a; fmt_n "%d" b; fmt_n "%d" c]
let shift32 (a : int) (k : int) : int list =
  let x = i32_of_int a in
  let a = i32_lsl x k in let b = i32_lsr x k in let c = i32_asr x k in [i32_to_int a; i32_to_int b; i32_to_int c]
let shiftint (a : int) (k : int) : int list = let x = int_lsl a k in let y = int_lsr a k in [x; y]
let cmp64s (a : int) (b : int) (c : int) (d : int) : int * bool * bool * bool =
  let x = mk64 a b and y = mk64 c d in (cmp64 x y, lt64 x y, ge64 x y, eq64 x y)
let cmp32s (a : int) (b : int) : int * bool * bool * bool =
  let x = i32_of_int a and y = i32_of_int b in (cmp32 x y, lt32 x y, le32 x y, eq32 x y)
let pint (s : string) : int = int_of_string s
let p32 (s : string) : int = i32_to_int (i32_of_string s)
let p64 (s : string) : string = fmt_i64 "%d" (i64_of_string s)
let pn (s : string) : string = fmt_n "%d" (n_of_string s)
let sc (s : string) : int = Stdlib.Scanf.sscanf s "%x" id
let sc32 (s : string) : int = i32_to_int (Stdlib.Scanf.sscanf s "%lx" id)
let sc64 (s : string) : string = fmt_i64 "%d" (Stdlib.Scanf.sscanf s "%Lx" id)
let scn (s : string) : string = fmt_n "%d" (Stdlib.Scanf.sscanf s "%nx" id)
let lit () : int * int * string * string * string =
  (i32_to_int 0x80000000l, i32_to_int (-1l), fmt_i64 "%d" 0x8000000000000000L, fmt_n "%x" (-1n), fmt_i64 "%d" 0L)
(* lhl-case: i32 [1214867]
*)
(* lhl-case: int_fmt_d [1214867]
*)
(* lhl-case: int_fmt_x [1214867]
*)
(* lhl-case: i32_fmt_d [1214867]
*)
(* lhl-case: i32_fmt_x [1214867]
*)
(* lhl-case: spx [1214867]
*)
(* lhl-case: spd [1214867]
*)
(* lhl-case: sp32x [1214867]
*)
(* lhl-case: sp32d [1214867]
*)
(* lhl-case: i32 [-256]
*)
(* lhl-case: int_fmt_d [-256]
*)
(* lhl-case: int_fmt_x [-256]
*)
(* lhl-case: i32_fmt_d [-256]
*)
(* lhl-case: i32_fmt_x [-256]
*)
(* lhl-case: spx [-256]
*)
(* lhl-case: spd [-256]
*)
(* lhl-case: sp32x [-256]
*)
(* lhl-case: sp32d [-256]
*)
(* lhl-case: i32 [-162800893723814979]
*)
(* lhl-case: int_fmt_d [-162800893723814979]
*)
(* lhl-case: int_fmt_x [-162800893723814979]
*)
(* lhl-case: i32_fmt_d [-162800893723814979]
*)
(* lhl-case: i32_fmt_x [-162800893723814979]
*)
(* lhl-case: spx [-162800893723814979]
*)
(* lhl-case: spd [-162800893723814979]
*)
(* lhl-case: sp32x [-162800893723814979]
*)
(* lhl-case: sp32d [-162800893723814979]
*)
(* lhl-case: i32 [-2147483648]
*)
(* lhl-case: int_fmt_d [-2147483648]
*)
(* lhl-case: int_fmt_x [-2147483648]
*)
(* lhl-case: i32_fmt_d [-2147483648]
*)
(* lhl-case: i32_fmt_x [-2147483648]
*)
(* lhl-case: spx [-2147483648]
*)
(* lhl-case: spd [-2147483648]
*)
(* lhl-case: sp32x [-2147483648]
*)
(* lhl-case: sp32d [-2147483648]
*)
(* lhl-case: i32 [1]
*)
(* lhl-case: int_fmt_d [1]
*)
(* lhl-case: int_fmt_x [1]
*)
(* lhl-case: i32_fmt_d [1]
*)
(* lhl-case: i32_fmt_x [1]
*)
(* lhl-case: spx [1]
*)
(* lhl-case: spd [1]
*)
(* lhl-case: sp32x [1]
*)
(* lhl-case: sp32d [1]
*)
(* lhl-case: i32 [-3]
*)
(* lhl-case: int_fmt_d [-3]
*)
(* lhl-case: int_fmt_x [-3]
*)
(* lhl-case: i32_fmt_d [-3]
*)
(* lhl-case: i32_fmt_x [-3]
*)
(* lhl-case: spx [-3]
*)
(* lhl-case: spd [-3]
*)
(* lhl-case: sp32x [-3]
*)
(* lhl-case: sp32d [-3]
*)
(* lhl-case: i32 [-50502897]
*)
(* lhl-case: int_fmt_d [-50502897]
*)
(* lhl-case: int_fmt_x [-50502897]
*)
(* lhl-case: i32_fmt_d [-50502897]
*)
(* lhl-case: i32_fmt_x [-50502897]
*)
(* lhl-case: spx [-50502897]
*)
(* lhl-case: spd [-50502897]
*)
(* lhl-case: sp32x [-50502897]
*)
(* lhl-case: sp32d [-50502897]
*)
(* lhl-case: i32 [-109208842]
*)
(* lhl-case: int_fmt_d [-109208842]
*)
(* lhl-case: int_fmt_x [-109208842]
*)
(* lhl-case: i32_fmt_d [-109208842]
*)
(* lhl-case: i32_fmt_x [-109208842]
*)
(* lhl-case: spx [-109208842]
*)
(* lhl-case: spd [-109208842]
*)
(* lhl-case: sp32x [-109208842]
*)
(* lhl-case: sp32d [-109208842]
*)
(* lhl-case: i32 [6093876249301482]
*)
(* lhl-case: int_fmt_d [6093876249301482]
*)
(* lhl-case: int_fmt_x [6093876249301482]
*)
(* lhl-case: i32_fmt_d [6093876249301482]
*)
(* lhl-case: i32_fmt_x [6093876249301482]
*)
(* lhl-case: spx [6093876249301482]
*)
(* lhl-case: spd [6093876249301482]
*)
(* lhl-case: sp32x [6093876249301482]
*)
(* lhl-case: sp32d [6093876249301482]
*)
(* lhl-case: i32 [31397191]
*)
(* lhl-case: int_fmt_d [31397191]
*)
(* lhl-case: int_fmt_x [31397191]
*)
(* lhl-case: i32_fmt_d [31397191]
*)
(* lhl-case: i32_fmt_x [31397191]
*)
(* lhl-case: spx [31397191]
*)
(* lhl-case: spd [31397191]
*)
(* lhl-case: sp32x [31397191]
*)
(* lhl-case: sp32d [31397191]
*)
(* lhl-case: s64 [-19722529, 35278689784586563]
*)
(* lhl-case: x64 [-19722529, 35278689784586563]
*)
(* lhl-case: to_int64 [-19722529, 35278689784586563]
*)
(* lhl-case: to_i32_of64 [-19722529, 35278689784586563]
*)
(* lhl-case: n_round [-19722529, 35278689784586563]
*)
(* lhl-case: n_fmt [-19722529, 35278689784586563]
*)
(* lhl-case: sp64x [-19722529, 35278689784586563]
*)
(* lhl-case: spnx [-19722529, 35278689784586563]
*)
(* lhl-case: sp64d [-19722529, 35278689784586563]
*)
(* lhl-case: s64 [516768, 2204079998]
*)
(* lhl-case: x64 [516768, 2204079998]
*)
(* lhl-case: to_int64 [516768, 2204079998]
*)
(* lhl-case: to_i32_of64 [516768, 2204079998]
*)
(* lhl-case: n_round [516768, 2204079998]
*)
(* lhl-case: n_fmt [516768, 2204079998]
*)
(* lhl-case: sp64x [516768, 2204079998]
*)
(* lhl-case: spnx [516768, 2204079998]
*)
(* lhl-case: sp64d [516768, 2204079998]
*)
(* lhl-case: s64 [3925955251840, -3403126493341871]
*)
(* lhl-case: x64 [3925955251840, -3403126493341871]
*)
(* lhl-case: to_int64 [3925955251840, -3403126493341871]
*)
(* lhl-case: to_i32_of64 [3925955251840, -3403126493341871]
*)
(* lhl-case: n_round [3925955251840, -3403126493341871]
*)
(* lhl-case: n_fmt [3925955251840, -3403126493341871]
*)
(* lhl-case: sp64x [3925955251840, -3403126493341871]
*)
(* lhl-case: spnx [3925955251840, -3403126493341871]
*)
(* lhl-case: sp64d [3925955251840, -3403126493341871]
*)
(* lhl-case: s64 [62, 2545960]
*)
(* lhl-case: x64 [62, 2545960]
*)
(* lhl-case: to_int64 [62, 2545960]
*)
(* lhl-case: to_i32_of64 [62, 2545960]
*)
(* lhl-case: n_round [62, 2545960]
*)
(* lhl-case: n_fmt [62, 2545960]
*)
(* lhl-case: sp64x [62, 2545960]
*)
(* lhl-case: spnx [62, 2545960]
*)
(* lhl-case: sp64d [62, 2545960]
*)
(* lhl-case: s64 [-5574, 65685676219]
*)
(* lhl-case: x64 [-5574, 65685676219]
*)
(* lhl-case: to_int64 [-5574, 65685676219]
*)
(* lhl-case: to_i32_of64 [-5574, 65685676219]
*)
(* lhl-case: n_round [-5574, 65685676219]
*)
(* lhl-case: n_fmt [-5574, 65685676219]
*)
(* lhl-case: sp64x [-5574, 65685676219]
*)
(* lhl-case: spnx [-5574, 65685676219]
*)
(* lhl-case: sp64d [-5574, 65685676219]
*)
(* lhl-case: s64 [4294967295, -2147483649]
*)
(* lhl-case: x64 [4294967295, -2147483649]
*)
(* lhl-case: to_int64 [4294967295, -2147483649]
*)
(* lhl-case: to_i32_of64 [4294967295, -2147483649]
*)
(* lhl-case: n_round [4294967295, -2147483649]
*)
(* lhl-case: n_fmt [4294967295, -2147483649]
*)
(* lhl-case: sp64x [4294967295, -2147483649]
*)
(* lhl-case: spnx [4294967295, -2147483649]
*)
(* lhl-case: sp64d [4294967295, -2147483649]
*)
(* lhl-case: s64 [94500, 237738563129577933]
*)
(* lhl-case: x64 [94500, 237738563129577933]
*)
(* lhl-case: to_int64 [94500, 237738563129577933]
*)
(* lhl-case: to_i32_of64 [94500, 237738563129577933]
*)
(* lhl-case: n_round [94500, 237738563129577933]
*)
(* lhl-case: n_fmt [94500, 237738563129577933]
*)
(* lhl-case: sp64x [94500, 237738563129577933]
*)
(* lhl-case: spnx [94500, 237738563129577933]
*)
(* lhl-case: sp64d [94500, 237738563129577933]
*)
(* lhl-case: s64 [342554119, -49632]
*)
(* lhl-case: x64 [342554119, -49632]
*)
(* lhl-case: to_int64 [342554119, -49632]
*)
(* lhl-case: to_i32_of64 [342554119, -49632]
*)
(* lhl-case: n_round [342554119, -49632]
*)
(* lhl-case: n_fmt [342554119, -49632]
*)
(* lhl-case: sp64x [342554119, -49632]
*)
(* lhl-case: spnx [342554119, -49632]
*)
(* lhl-case: sp64d [342554119, -49632]
*)
(* lhl-case: s64 [13766995227802, -4]
*)
(* lhl-case: x64 [13766995227802, -4]
*)
(* lhl-case: to_int64 [13766995227802, -4]
*)
(* lhl-case: to_i32_of64 [13766995227802, -4]
*)
(* lhl-case: n_round [13766995227802, -4]
*)
(* lhl-case: n_fmt [13766995227802, -4]
*)
(* lhl-case: sp64x [13766995227802, -4]
*)
(* lhl-case: spnx [13766995227802, -4]
*)
(* lhl-case: sp64d [13766995227802, -4]
*)
(* lhl-case: s64 [561917792312311727, -15816]
*)
(* lhl-case: x64 [561917792312311727, -15816]
*)
(* lhl-case: to_int64 [561917792312311727, -15816]
*)
(* lhl-case: to_i32_of64 [561917792312311727, -15816]
*)
(* lhl-case: n_round [561917792312311727, -15816]
*)
(* lhl-case: n_fmt [561917792312311727, -15816]
*)
(* lhl-case: sp64x [561917792312311727, -15816]
*)
(* lhl-case: spnx [561917792312311727, -15816]
*)
(* lhl-case: sp64d [561917792312311727, -15816]
*)
(* lhl-case: i32_ops [1595245232, -1801389593]
*)
(* lhl-case: i64_ops [7, -2147483648, 1, -2658286389518530]
*)
(* lhl-case: n_ops [-2043862724, 896963529643, -2147483648, -6734752979]
*)
(* lhl-case: i32_ops [81402139058, -454751059]
*)
(* lhl-case: i64_ops [-845560638183370, 4611686018427387903, 6043398, 0]
*)
(* lhl-case: n_ops [-3, -92, -1702041, 32303630765421473]
*)
(* lhl-case: i32_ops [2052234147, -84202392]
*)
(* lhl-case: i64_ops [-19375, 468, -510943006285453, 4026306803244528]
*)
(* lhl-case: n_ops [-14612, -166713, 7, 256]
*)
(* lhl-case: i32_ops [11583627, 586013629]
*)
(* lhl-case: i64_ops [-104756024649108, 62555016742791, 4294967296, 0]
*)
(* lhl-case: n_ops [-8513655967418218, 197567244243674, 14, -9]
*)
(* lhl-case: i32_ops [-1291413343, 1670789566]
*)
(* lhl-case: i64_ops [47567930180121714, 117186246578, -5764343804679478, 4294967296]
*)
(* lhl-case: n_ops [941021, -1097730147178628945, 255, -15221264099]
*)
(* lhl-case: i32_ops [-256, -1241063684]
*)
(* lhl-case: i64_ops [21389088298528, -274225417748891210, -128029473, -2147483649]
*)
(* lhl-case: n_ops [2147483647, -8064, -1863002688, 159346]
*)
(* lhl-case: i32_ops [238121025, 258969951]
*)
(* lhl-case: i64_ops [-6810, 2147483647, -12825195682, 869068547]
*)
(* lhl-case: n_ops [-2459, 0, -98, -70576576459]
*)
(* lhl-case: i32_ops [-1113948039, -1833432339]
*)
(* lhl-case: i64_ops [-17, -30123734311490, 245148755680964, 37]
*)
(* lhl-case: n_ops [-473559420549434, 24496059225, 2147483648, 2147483648]
*)
(* lhl-case: shift64 [99854, 2147483648, 0]
*)
(* lhl-case: shiftn [-26763516670383447, -1, 0]
*)
(* lhl-case: shift64 [2190476544706, 256, 1]
*)
(* lhl-case: shiftn [256, -2147483648, 1]
*)
(* lhl-case: shift64 [4732856953, -2147483649, 31]
*)
(* lhl-case: shiftn [44415441104958582, 22, 31]
*)
(* lhl-case: shift64 [0, 6082750359125056, 32]
*)
(* lhl-case: shiftn [-51616166823697, -2097460669535, 32]
*)
(* lhl-case: shift64 [599273, -2147483649, 63]
*)
(* lhl-case: shiftn [-1, 0, 63]
*)
(* lhl-case: shift64 [-4611686018427387904, 2746087827, 2]
*)
(* lhl-case: shiftn [90258315446, 2069551460507413, 2]
*)
(* lhl-case: shift32 [-2147483649, 0]
*)
(* lhl-case: shift32 [-1, 1]
*)
(* lhl-case: shift32 [764108, 30]
*)
(* lhl-case: shift32 [60589, 31]
*)
(* lhl-case: shift32 [417504534178893, 0]
*)
(* lhl-case: shiftint [680367715471, 0]
*)
(* lhl-case: shiftint [-2216955741145342417, 1]
*)
(* lhl-case: shiftint [255, 61]
*)
(* lhl-case: shiftint [-200039898486890306, 62]
*)
(* lhl-case: shiftint [-256, 53]
*)
(* lhl-case: cmp64s [2143006, -7035586094, -4611686018427387904, 0]
*)
(* lhl-case: cmp32s [-25611005602773114, -141327441604]
*)
(* lhl-case: cmp64s [2147483648, 124248570, -141261399770416049, -58348253685]
*)
(* lhl-case: cmp32s [-8004650406757, -22215355]
*)
(* lhl-case: cmp64s [9143, 8797899097770906, -845, 46987]
*)
(* lhl-case: cmp32s [-8, -959]
*)
(* lhl-case: cmp64s [-11563386669849752, -1, -159521022475, -3342352]
*)
(* lhl-case: cmp32s [-2147483649, 254434118119613551]
*)
(* lhl-case: cmp64s [-24111, -3989, 249, 1222]
*)
(* lhl-case: cmp32s [4294967295, 23017037637053]
*)
(* lhl-case: cmp64s [1825936, 535925647150032341, 21420, 7418185299]
*)
(* lhl-case: cmp32s [-1785605803630, 2056306257435242151]
*)
(* lhl-case: cmp64s [5, 6, 5, 6]
*)
(* lhl-case: cmp32s [7, 7]
*)
(* lhl-case: pint [{"str": "0"}]
*)
(* lhl-case: p32 [{"str": "0"}]
*)
(* lhl-case: p64 [{"str": "0"}]
*)
(* lhl-case: pn [{"str": "0"}]
*)
(* lhl-case: pint [{"str": "-0"}]
*)
(* lhl-case: p32 [{"str": "-0"}]
*)
(* lhl-case: p64 [{"str": "-0"}]
*)
(* lhl-case: pn [{"str": "-0"}]
*)
(* lhl-case: pint [{"str": "+0"}]
*)
(* lhl-case: p32 [{"str": "+0"}]
*)
(* lhl-case: p64 [{"str": "+0"}]
*)
(* lhl-case: pn [{"str": "+0"}]
*)
(* lhl-case: pint [{"str": "1_000"}]
*)
(* lhl-case: p32 [{"str": "1_000"}]
*)
(* lhl-case: p64 [{"str": "1_000"}]
*)
(* lhl-case: pn [{"str": "1_000"}]
*)
(* lhl-case: pint [{"str": "_1"}]
*)
(* lhl-case: p32 [{"str": "_1"}]
*)
(* lhl-case: p64 [{"str": "_1"}]
*)
(* lhl-case: pn [{"str": "_1"}]
*)
(* lhl-case: pint [{"str": "1_"}]
*)
(* lhl-case: p32 [{"str": "1_"}]
*)
(* lhl-case: p64 [{"str": "1_"}]
*)
(* lhl-case: pn [{"str": "1_"}]
*)
(* lhl-case: pint [{"str": "0x"}]
*)
(* lhl-case: p32 [{"str": "0x"}]
*)
(* lhl-case: p64 [{"str": "0x"}]
*)
(* lhl-case: pn [{"str": "0x"}]
*)
(* lhl-case: pint [{"str": "0x_1"}]
*)
(* lhl-case: p32 [{"str": "0x_1"}]
*)
(* lhl-case: p64 [{"str": "0x_1"}]
*)
(* lhl-case: pn [{"str": "0x_1"}]
*)
(* lhl-case: pint [{"str": "0x1_"}]
*)
(* lhl-case: p32 [{"str": "0x1_"}]
*)
(* lhl-case: p64 [{"str": "0x1_"}]
*)
(* lhl-case: pn [{"str": "0x1_"}]
*)
(* lhl-case: pint [{"str": "-0x8000000000000000"}]
*)
(* lhl-case: p32 [{"str": "-0x8000000000000000"}]
*)
(* lhl-case: p64 [{"str": "-0x8000000000000000"}]
*)
(* lhl-case: pn [{"str": "-0x8000000000000000"}]
*)
(* lhl-case: pint [{"str": "0x7fffffffffffffff"}]
*)
(* lhl-case: p32 [{"str": "0x7fffffffffffffff"}]
*)
(* lhl-case: p64 [{"str": "0x7fffffffffffffff"}]
*)
(* lhl-case: pn [{"str": "0x7fffffffffffffff"}]
*)
(* lhl-case: pint [{"str": "0x8000000000000000"}]
*)
(* lhl-case: p32 [{"str": "0x8000000000000000"}]
*)
(* lhl-case: p64 [{"str": "0x8000000000000000"}]
*)
(* lhl-case: pn [{"str": "0x8000000000000000"}]
*)
(* lhl-case: pint [{"str": "-0x7fffffffffffffff"}]
*)
(* lhl-case: p32 [{"str": "-0x7fffffffffffffff"}]
*)
(* lhl-case: p64 [{"str": "-0x7fffffffffffffff"}]
*)
(* lhl-case: pn [{"str": "-0x7fffffffffffffff"}]
*)
(* lhl-case: pint [{"str": "4611686018427387903"}]
*)
(* lhl-case: p32 [{"str": "4611686018427387903"}]
*)
(* lhl-case: p64 [{"str": "4611686018427387903"}]
*)
(* lhl-case: pn [{"str": "4611686018427387903"}]
*)
(* lhl-case: pint [{"str": "4611686018427387904"}]
*)
(* lhl-case: p32 [{"str": "4611686018427387904"}]
*)
(* lhl-case: p64 [{"str": "4611686018427387904"}]
*)
(* lhl-case: pn [{"str": "4611686018427387904"}]
*)
(* lhl-case: pint [{"str": "-4611686018427387904"}]
*)
(* lhl-case: p32 [{"str": "-4611686018427387904"}]
*)
(* lhl-case: p64 [{"str": "-4611686018427387904"}]
*)
(* lhl-case: pn [{"str": "-4611686018427387904"}]
*)
(* lhl-case: pint [{"str": "-4611686018427387905"}]
*)
(* lhl-case: p32 [{"str": "-4611686018427387905"}]
*)
(* lhl-case: p64 [{"str": "-4611686018427387905"}]
*)
(* lhl-case: pn [{"str": "-4611686018427387905"}]
*)
(* lhl-case: pint [{"str": "0u4611686018427387904"}]
*)
(* lhl-case: p32 [{"str": "0u4611686018427387904"}]
*)
(* lhl-case: p64 [{"str": "0u4611686018427387904"}]
*)
(* lhl-case: pn [{"str": "0u4611686018427387904"}]
*)
(* lhl-case: pint [{"str": "0u9223372036854775807"}]
*)
(* lhl-case: p32 [{"str": "0u9223372036854775807"}]
*)
(* lhl-case: p64 [{"str": "0u9223372036854775807"}]
*)
(* lhl-case: pn [{"str": "0u9223372036854775807"}]
*)
(* lhl-case: pint [{"str": "0u9223372036854775808"}]
*)
(* lhl-case: p32 [{"str": "0u9223372036854775808"}]
*)
(* lhl-case: p64 [{"str": "0u9223372036854775808"}]
*)
(* lhl-case: pn [{"str": "0u9223372036854775808"}]
*)
(* lhl-case: pint [{"str": "2147483647"}]
*)
(* lhl-case: p32 [{"str": "2147483647"}]
*)
(* lhl-case: p64 [{"str": "2147483647"}]
*)
(* lhl-case: pn [{"str": "2147483647"}]
*)
(* lhl-case: pint [{"str": "2147483648"}]
*)
(* lhl-case: p32 [{"str": "2147483648"}]
*)
(* lhl-case: p64 [{"str": "2147483648"}]
*)
(* lhl-case: pn [{"str": "2147483648"}]
*)
(* lhl-case: pint [{"str": "-2147483648"}]
*)
(* lhl-case: p32 [{"str": "-2147483648"}]
*)
(* lhl-case: p64 [{"str": "-2147483648"}]
*)
(* lhl-case: pn [{"str": "-2147483648"}]
*)
(* lhl-case: pint [{"str": "-2147483649"}]
*)
(* lhl-case: p32 [{"str": "-2147483649"}]
*)
(* lhl-case: p64 [{"str": "-2147483649"}]
*)
(* lhl-case: pn [{"str": "-2147483649"}]
*)
(* lhl-case: pint [{"str": "0xffffffff"}]
*)
(* lhl-case: p32 [{"str": "0xffffffff"}]
*)
(* lhl-case: p64 [{"str": "0xffffffff"}]
*)
(* lhl-case: pn [{"str": "0xffffffff"}]
*)
(* lhl-case: pint [{"str": "0x100000000"}]
*)
(* lhl-case: p32 [{"str": "0x100000000"}]
*)
(* lhl-case: p64 [{"str": "0x100000000"}]
*)
(* lhl-case: pn [{"str": "0x100000000"}]
*)
(* lhl-case: pint [{"str": "-0xffffffff"}]
*)
(* lhl-case: p32 [{"str": "-0xffffffff"}]
*)
(* lhl-case: p64 [{"str": "-0xffffffff"}]
*)
(* lhl-case: pn [{"str": "-0xffffffff"}]
*)
(* lhl-case: pint [{"str": "0u4294967295"}]
*)
(* lhl-case: p32 [{"str": "0u4294967295"}]
*)
(* lhl-case: p64 [{"str": "0u4294967295"}]
*)
(* lhl-case: pn [{"str": "0u4294967295"}]
*)
(* lhl-case: pint [{"str": "0u4294967296"}]
*)
(* lhl-case: p32 [{"str": "0u4294967296"}]
*)
(* lhl-case: p64 [{"str": "0u4294967296"}]
*)
(* lhl-case: pn [{"str": "0u4294967296"}]
*)
(* lhl-case: pint [{"str": "9223372036854775807"}]
*)
(* lhl-case: p32 [{"str": "9223372036854775807"}]
*)
(* lhl-case: p64 [{"str": "9223372036854775807"}]
*)
(* lhl-case: pn [{"str": "9223372036854775807"}]
*)
(* lhl-case: pint [{"str": "9223372036854775808"}]
*)
(* lhl-case: p32 [{"str": "9223372036854775808"}]
*)
(* lhl-case: p64 [{"str": "9223372036854775808"}]
*)
(* lhl-case: pn [{"str": "9223372036854775808"}]
*)
(* lhl-case: pint [{"str": "-9223372036854775808"}]
*)
(* lhl-case: p32 [{"str": "-9223372036854775808"}]
*)
(* lhl-case: p64 [{"str": "-9223372036854775808"}]
*)
(* lhl-case: pn [{"str": "-9223372036854775808"}]
*)
(* lhl-case: pint [{"str": "-9223372036854775809"}]
*)
(* lhl-case: p32 [{"str": "-9223372036854775809"}]
*)
(* lhl-case: p64 [{"str": "-9223372036854775809"}]
*)
(* lhl-case: pn [{"str": "-9223372036854775809"}]
*)
(* lhl-case: pint [{"str": "0xffffffffffffffff"}]
*)
(* lhl-case: p32 [{"str": "0xffffffffffffffff"}]
*)
(* lhl-case: p64 [{"str": "0xffffffffffffffff"}]
*)
(* lhl-case: pn [{"str": "0xffffffffffffffff"}]
*)
(* lhl-case: pint [{"str": "0x10000000000000000"}]
*)
(* lhl-case: p32 [{"str": "0x10000000000000000"}]
*)
(* lhl-case: p64 [{"str": "0x10000000000000000"}]
*)
(* lhl-case: pn [{"str": "0x10000000000000000"}]
*)
(* lhl-case: pint [{"str": "18446744073709551615"}]
*)
(* lhl-case: p32 [{"str": "18446744073709551615"}]
*)
(* lhl-case: p64 [{"str": "18446744073709551615"}]
*)
(* lhl-case: pn [{"str": "18446744073709551615"}]
*)
(* lhl-case: pint [{"str": "18446744073709551616"}]
*)
(* lhl-case: p32 [{"str": "18446744073709551616"}]
*)
(* lhl-case: p64 [{"str": "18446744073709551616"}]
*)
(* lhl-case: pn [{"str": "18446744073709551616"}]
*)
(* lhl-case: pint [{"str": "0u18446744073709551615"}]
*)
(* lhl-case: p32 [{"str": "0u18446744073709551615"}]
*)
(* lhl-case: p64 [{"str": "0u18446744073709551615"}]
*)
(* lhl-case: pn [{"str": "0u18446744073709551615"}]
*)
(* lhl-case: pint [{"str": "0u18446744073709551616"}]
*)
(* lhl-case: p32 [{"str": "0u18446744073709551616"}]
*)
(* lhl-case: p64 [{"str": "0u18446744073709551616"}]
*)
(* lhl-case: pn [{"str": "0u18446744073709551616"}]
*)
(* lhl-case: pint [{"str": "0b101"}]
*)
(* lhl-case: p32 [{"str": "0b101"}]
*)
(* lhl-case: p64 [{"str": "0b101"}]
*)
(* lhl-case: pn [{"str": "0b101"}]
*)
(* lhl-case: pint [{"str": "0B11"}]
*)
(* lhl-case: p32 [{"str": "0B11"}]
*)
(* lhl-case: p64 [{"str": "0B11"}]
*)
(* lhl-case: pn [{"str": "0B11"}]
*)
(* lhl-case: pint [{"str": "0b2"}]
*)
(* lhl-case: p32 [{"str": "0b2"}]
*)
(* lhl-case: p64 [{"str": "0b2"}]
*)
(* lhl-case: pn [{"str": "0b2"}]
*)
(* lhl-case: pint [{"str": "0o777"}]
*)
(* lhl-case: p32 [{"str": "0o777"}]
*)
(* lhl-case: p64 [{"str": "0o777"}]
*)
(* lhl-case: pn [{"str": "0o777"}]
*)
(* lhl-case: pint [{"str": "0O17"}]
*)
(* lhl-case: p32 [{"str": "0O17"}]
*)
(* lhl-case: p64 [{"str": "0O17"}]
*)
(* lhl-case: pn [{"str": "0O17"}]
*)
(* lhl-case: pint [{"str": "0o8"}]
*)
(* lhl-case: p32 [{"str": "0o8"}]
*)
(* lhl-case: p64 [{"str": "0o8"}]
*)
(* lhl-case: pn [{"str": "0o8"}]
*)
(* lhl-case: pint [{"str": "0X1F"}]
*)
(* lhl-case: p32 [{"str": "0X1F"}]
*)
(* lhl-case: p64 [{"str": "0X1F"}]
*)
(* lhl-case: pn [{"str": "0X1F"}]
*)
(* lhl-case: pint [{"str": "0xfF"}]
*)
(* lhl-case: p32 [{"str": "0xfF"}]
*)
(* lhl-case: p64 [{"str": "0xfF"}]
*)
(* lhl-case: pn [{"str": "0xfF"}]
*)
(* lhl-case: pint [{"str": "1a"}]
*)
(* lhl-case: p32 [{"str": "1a"}]
*)
(* lhl-case: p64 [{"str": "1a"}]
*)
(* lhl-case: pn [{"str": "1a"}]
*)
(* lhl-case: pint [{"str": "a1"}]
*)
(* lhl-case: p32 [{"str": "a1"}]
*)
(* lhl-case: p64 [{"str": "a1"}]
*)
(* lhl-case: pn [{"str": "a1"}]
*)
(* lhl-case: pint [{"str": " 1"}]
*)
(* lhl-case: p32 [{"str": " 1"}]
*)
(* lhl-case: p64 [{"str": " 1"}]
*)
(* lhl-case: pn [{"str": " 1"}]
*)
(* lhl-case: pint [{"str": "1 "}]
*)
(* lhl-case: p32 [{"str": "1 "}]
*)
(* lhl-case: p64 [{"str": "1 "}]
*)
(* lhl-case: pn [{"str": "1 "}]
*)
(* lhl-case: pint [{"str": ""}]
*)
(* lhl-case: p32 [{"str": ""}]
*)
(* lhl-case: p64 [{"str": ""}]
*)
(* lhl-case: pn [{"str": ""}]
*)
(* lhl-case: pint [{"str": "-"}]
*)
(* lhl-case: p32 [{"str": "-"}]
*)
(* lhl-case: p64 [{"str": "-"}]
*)
(* lhl-case: pn [{"str": "-"}]
*)
(* lhl-case: pint [{"str": "+"}]
*)
(* lhl-case: p32 [{"str": "+"}]
*)
(* lhl-case: p64 [{"str": "+"}]
*)
(* lhl-case: pn [{"str": "+"}]
*)
(* lhl-case: pint [{"str": "--1"}]
*)
(* lhl-case: p32 [{"str": "--1"}]
*)
(* lhl-case: p64 [{"str": "--1"}]
*)
(* lhl-case: pn [{"str": "--1"}]
*)
(* lhl-case: pint [{"str": "+-1"}]
*)
(* lhl-case: p32 [{"str": "+-1"}]
*)
(* lhl-case: p64 [{"str": "+-1"}]
*)
(* lhl-case: pn [{"str": "+-1"}]
*)
(* lhl-case: pint [{"str": "12\u00003"}]
*)
(* lhl-case: p32 [{"str": "12\u00003"}]
*)
(* lhl-case: p64 [{"str": "12\u00003"}]
*)
(* lhl-case: pn [{"str": "12\u00003"}]
*)
(* lhl-case: pint [{"str": "0b"}]
*)
(* lhl-case: p32 [{"str": "0b"}]
*)
(* lhl-case: p64 [{"str": "0b"}]
*)
(* lhl-case: pn [{"str": "0b"}]
*)
(* lhl-case: pint [{"str": "0u"}]
*)
(* lhl-case: p32 [{"str": "0u"}]
*)
(* lhl-case: p64 [{"str": "0u"}]
*)
(* lhl-case: pn [{"str": "0u"}]
*)
(* lhl-case: pint [{"str": "0o"}]
*)
(* lhl-case: p32 [{"str": "0o"}]
*)
(* lhl-case: p64 [{"str": "0o"}]
*)
(* lhl-case: pn [{"str": "0o"}]
*)
(* lhl-case: pint [{"str": "00x1"}]
*)
(* lhl-case: p32 [{"str": "00x1"}]
*)
(* lhl-case: p64 [{"str": "00x1"}]
*)
(* lhl-case: pn [{"str": "00x1"}]
*)
(* lhl-case: pint [{"str": "0_x1"}]
*)
(* lhl-case: p32 [{"str": "0_x1"}]
*)
(* lhl-case: p64 [{"str": "0_x1"}]
*)
(* lhl-case: pn [{"str": "0_x1"}]
*)
(* lhl-case: pint [{"str": "99999999999999999999999"}]
*)
(* lhl-case: p32 [{"str": "99999999999999999999999"}]
*)
(* lhl-case: p64 [{"str": "99999999999999999999999"}]
*)
(* lhl-case: pn [{"str": "99999999999999999999999"}]
*)
(* lhl-case: pint [{"str": "-99999999999999999999999"}]
*)
(* lhl-case: p32 [{"str": "-99999999999999999999999"}]
*)
(* lhl-case: p64 [{"str": "-99999999999999999999999"}]
*)
(* lhl-case: pn [{"str": "-99999999999999999999999"}]
*)
(* lhl-case: pint [{"str": "0x0000000000000000000000001"}]
*)
(* lhl-case: p32 [{"str": "0x0000000000000000000000001"}]
*)
(* lhl-case: p64 [{"str": "0x0000000000000000000000001"}]
*)
(* lhl-case: pn [{"str": "0x0000000000000000000000001"}]
*)
(* lhl-case: sc [{"str": "0"}]
*)
(* lhl-case: sc32 [{"str": "0"}]
*)
(* lhl-case: sc64 [{"str": "0"}]
*)
(* lhl-case: scn [{"str": "0"}]
*)
(* lhl-case: sc [{"str": "1"}]
*)
(* lhl-case: sc32 [{"str": "1"}]
*)
(* lhl-case: sc64 [{"str": "1"}]
*)
(* lhl-case: scn [{"str": "1"}]
*)
(* lhl-case: sc [{"str": "a"}]
*)
(* lhl-case: sc32 [{"str": "a"}]
*)
(* lhl-case: sc64 [{"str": "a"}]
*)
(* lhl-case: scn [{"str": "a"}]
*)
(* lhl-case: sc [{"str": "F"}]
*)
(* lhl-case: sc32 [{"str": "F"}]
*)
(* lhl-case: sc64 [{"str": "F"}]
*)
(* lhl-case: scn [{"str": "F"}]
*)
(* lhl-case: sc [{"str": "ff"}]
*)
(* lhl-case: sc32 [{"str": "ff"}]
*)
(* lhl-case: sc64 [{"str": "ff"}]
*)
(* lhl-case: scn [{"str": "ff"}]
*)
(* lhl-case: sc [{"str": "7fffffff"}]
*)
(* lhl-case: sc32 [{"str": "7fffffff"}]
*)
(* lhl-case: sc64 [{"str": "7fffffff"}]
*)
(* lhl-case: scn [{"str": "7fffffff"}]
*)
(* lhl-case: sc [{"str": "80000000"}]
*)
(* lhl-case: sc32 [{"str": "80000000"}]
*)
(* lhl-case: sc64 [{"str": "80000000"}]
*)
(* lhl-case: scn [{"str": "80000000"}]
*)
(* lhl-case: sc [{"str": "ffffffff"}]
*)
(* lhl-case: sc32 [{"str": "ffffffff"}]
*)
(* lhl-case: sc64 [{"str": "ffffffff"}]
*)
(* lhl-case: scn [{"str": "ffffffff"}]
*)
(* lhl-case: sc [{"str": "100000000"}]
*)
(* lhl-case: sc32 [{"str": "100000000"}]
*)
(* lhl-case: sc64 [{"str": "100000000"}]
*)
(* lhl-case: scn [{"str": "100000000"}]
*)
(* lhl-case: sc [{"str": "3fffffffffffffff"}]
*)
(* lhl-case: sc32 [{"str": "3fffffffffffffff"}]
*)
(* lhl-case: sc64 [{"str": "3fffffffffffffff"}]
*)
(* lhl-case: scn [{"str": "3fffffffffffffff"}]
*)
(* lhl-case: sc [{"str": "4000000000000000"}]
*)
(* lhl-case: sc32 [{"str": "4000000000000000"}]
*)
(* lhl-case: sc64 [{"str": "4000000000000000"}]
*)
(* lhl-case: scn [{"str": "4000000000000000"}]
*)
(* lhl-case: sc [{"str": "7fffffffffffffff"}]
*)
(* lhl-case: sc32 [{"str": "7fffffffffffffff"}]
*)
(* lhl-case: sc64 [{"str": "7fffffffffffffff"}]
*)
(* lhl-case: scn [{"str": "7fffffffffffffff"}]
*)
(* lhl-case: sc [{"str": "8000000000000000"}]
*)
(* lhl-case: sc32 [{"str": "8000000000000000"}]
*)
(* lhl-case: sc64 [{"str": "8000000000000000"}]
*)
(* lhl-case: scn [{"str": "8000000000000000"}]
*)
(* lhl-case: sc [{"str": "ffffffffffffffff"}]
*)
(* lhl-case: sc32 [{"str": "ffffffffffffffff"}]
*)
(* lhl-case: sc64 [{"str": "ffffffffffffffff"}]
*)
(* lhl-case: scn [{"str": "ffffffffffffffff"}]
*)
(* lhl-case: sc [{"str": "10000000000000000"}]
*)
(* lhl-case: sc32 [{"str": "10000000000000000"}]
*)
(* lhl-case: sc64 [{"str": "10000000000000000"}]
*)
(* lhl-case: scn [{"str": "10000000000000000"}]
*)
(* lhl-case: sc [{"str": "0000000000000000000001"}]
*)
(* lhl-case: sc32 [{"str": "0000000000000000000001"}]
*)
(* lhl-case: sc64 [{"str": "0000000000000000000001"}]
*)
(* lhl-case: scn [{"str": "0000000000000000000001"}]
*)
(* lhl-case: sc [{"str": "DeadBeef"}]
*)
(* lhl-case: sc32 [{"str": "DeadBeef"}]
*)
(* lhl-case: sc64 [{"str": "DeadBeef"}]
*)
(* lhl-case: scn [{"str": "DeadBeef"}]
*)
(* lhl-case: sc [{"str": "123456789abcdef0"}]
*)
(* lhl-case: sc32 [{"str": "123456789abcdef0"}]
*)
(* lhl-case: sc64 [{"str": "123456789abcdef0"}]
*)
(* lhl-case: scn [{"str": "123456789abcdef0"}]
*)
(* lhl-case: lit [{"unit": true}]
*)
(* lhl-case: pint [{"str": "0U42"}]
*)
(* lhl-case: p32 [{"str": "0U42"}]
*)
(* lhl-case: p64 [{"str": "0U42"}]
*)
(* lhl-case: pn [{"str": "0U42"}]
*)
(* lhl-case: pint [{"str": "-0U7"}]
*)
(* lhl-case: p32 [{"str": "-0U7"}]
*)
(* lhl-case: p64 [{"str": "-0U7"}]
*)
(* lhl-case: pn [{"str": "-0U7"}]
*)
(* lhl-case: pint [{"str": "0U4294967295"}]
*)
(* lhl-case: p32 [{"str": "0U4294967295"}]
*)
(* lhl-case: p64 [{"str": "0U4294967295"}]
*)
(* lhl-case: pn [{"str": "0U4294967295"}]
*)
