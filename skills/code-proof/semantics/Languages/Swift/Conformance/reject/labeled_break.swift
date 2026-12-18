// expect-reject: labeled break
func f(_ n: Int) -> Int {
    var i = 0
    outer: while i < n {
        while true { break outer }
    }
    return i
}
