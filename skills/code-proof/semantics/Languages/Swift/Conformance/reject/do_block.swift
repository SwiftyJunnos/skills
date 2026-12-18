// expect-reject: errors: throw, try, do/catch, defer
func f(_ a: Int) -> Int {
    do { let b = a; return b }
}
