// expect-reject: expressions as statements
func f(_ a: Int) -> Int {
    let y = if a > 0 { 1 } else { 2 }
    return y
}
