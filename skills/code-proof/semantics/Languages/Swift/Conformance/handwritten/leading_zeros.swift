// Decimal literals with leading zeros: Swift has no leading-zero octal (octal is
// `0o17`), so `077` is the decimal 77, negative ones included.
func lit() -> (Int, Int, Int) { return (077, 007, 0) }
func neg() -> Int { return -077 }
func sum(_ a: Int) -> Int { return a + 0010 }
// lhl-case: lit []
// lhl-case: neg []
// lhl-case: sum [5]
// lhl-case: sum [-10]
