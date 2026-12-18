(* expect-reject: partial primitive application
*)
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
external blit : src:string -> src_pos:int -> dst:bytes -> dst_pos:int -> len:int -> unit = "caml_blit_string"
let app (g : dst_pos:int -> unit) : unit = g ~dst_pos:0
let f (s : string) (d : bytes) : unit = app (blit ~src:s ~src_pos:0 ~dst:d ~len:0)
