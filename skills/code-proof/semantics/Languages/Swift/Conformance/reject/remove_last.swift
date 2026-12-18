// expect-reject: method
func f(_ a: [Int]) -> Int {
    var b = a
    b.removeLast()
    return b.count
}
