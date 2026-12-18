// expect-reject: recursion
function f(int $n): int { if ($n < 1) { return 0; } return f($n - 1); }
