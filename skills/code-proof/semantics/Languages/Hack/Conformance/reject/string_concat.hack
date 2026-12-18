// expect-reject: token outside the slice: Dot
function f(int $x): int { $s = 'a' . 'b'; return $x; }
