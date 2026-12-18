// expect-reject: does not compile
function f(int $x): int { $y = $x++; return $y; }
