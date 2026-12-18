// Functions named by backtick-escaped keywords: the oracle's driver calls each
// entry function escaped (`if`(2)), as the program's own calls do.
// lhl-case: if [2]
// lhl-case: default [-1]
// lhl-case: return [9223372036854775807]
// lhl-case: true [5]
// lhl-case: nil [0]
// lhl-case: Self [3]
// lhl-case: repeat [4]
// lhl-case: switch [7]
// lhl-case: plain [10]
func `if`(_ x: Int) -> Int { return x + 1 }
func `default`(_ x: Int) -> Int { return `if`(x) * 2 }
func `return`(_ x: Int) -> Int { return `if`(x) }
func `true`(_ x: Int) -> Bool { return x > 3 }
func `nil`(_ x: Int) -> Int? { return x == 0 ? nil : x }
func `Self`(_ x: Int) -> (Int, Int) { return (x, `default`(x)) }
func `repeat`(_ x: Int) -> [Int] { var a: [Int] = []; for i in 0..<x { a.append(i) }; return a }
func `switch`(_ x: Int) -> Int { return `true`(x) ? `if`(x) : 0 }
func plain(_ x: Int) -> Int { return `switch`(x) + `default`(x) }
