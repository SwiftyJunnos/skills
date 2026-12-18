// The value `()`: returned, bound to a local, and as a statement.
func emptyRet() -> () { return () }
func viaUnit(_ a: Int) -> Int {
    let u: () = ()
    _ = u
    ()
    emptyRet()
    return a + 1
}
// lhl-case: emptyRet []
// lhl-case: viaUnit [41]
