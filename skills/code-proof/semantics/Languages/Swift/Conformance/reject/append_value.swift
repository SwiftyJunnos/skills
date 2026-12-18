// expect-reject: method call on a value
func f(_ a: [Int]) -> Int {
    var b = a
    let u: () = b.append(1)
    return b.count
}
