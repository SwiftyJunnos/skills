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
(* --intconv program forms of Base's int_conversions.ml and int_string_conversions.ml: top-level
   function values computed by local lets or chosen by an if (evaluated once at start, applied by
   callVal), `let module L = M in`, a char default of an optional parameter, and a slice module
   named Stdlib whose string_of_int is a real formatter (not a hidden string). *)
external ( + ) : int -> int -> int = "%addint"
external ( <= ) : int -> int -> bool = "%lessequal"
external ( < ) : int -> int -> bool = "%lessthan"
external ( && ) : bool -> bool -> bool = "%sequand"
external format_int : string -> int -> string = "caml_format_int"
external ( = ) : char -> char -> bool = "%equal"
external ref : 'a -> 'a ref = "%makemutable"
external ( ! ) : 'a ref -> 'a = "%field0"
external ( := ) : 'a ref -> 'a -> unit = "%setfield0"
let counter = ref 0
let bump (x : int) : int = counter := !counter + 1; x
let small_range = let lo = bump (-5) in let hi = bump 5 in fun (x : int) -> lo <= x && x <= hi
let in_small (x : int) : bool * int = (small_range x, !counter)
let width = 63
let pick = if width <= 32 then fun (_ : int) -> true else (let m = 7 in fun x -> x < m)
let use_pick (x : int) : bool = pick x
module M = struct let f (x : int) : int = x + 100 end
let via_letmodule (x : int) : int = let module L = M in L.f x
let delim ?(d = '_') (x : int) : bool = if x < 0 then d = '-' else d = '_'
let call_delim (x : int) : bool * bool = (delim x, delim ~d:'-' x)
let my_string_of_int (n : int) : string = format_int "%d" n
module Stdlib = struct let string_of_int = my_string_of_int end
module U = struct let to_string = Stdlib.string_of_int end
let shadowed (x : int) : string = U.to_string x
(* lhl-case: in_small [0]
*)
(* lhl-case: in_small [-6]
*)
(* lhl-case: in_small [5]
*)
(* lhl-case: use_pick [6]
*)
(* lhl-case: use_pick [7]
*)
(* lhl-case: via_letmodule [-100]
*)
(* lhl-case: call_delim [-1]
*)
(* lhl-case: call_delim [1]
*)
(* lhl-case: shadowed [-4611686018427387904]
*)
(* lhl-case: shadowed [42]
*)
