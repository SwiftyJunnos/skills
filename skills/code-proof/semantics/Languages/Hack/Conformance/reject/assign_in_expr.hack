// expect-reject: does not compile
function f(int $x): int { $y = 0; $z = ($y = $x); return $z; }
