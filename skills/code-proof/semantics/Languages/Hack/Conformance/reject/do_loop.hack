// expect-reject: do
function f(int $x): int { do { $x++; } while ($x < 3); return $x; }
