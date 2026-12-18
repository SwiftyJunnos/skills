// expect-reject: does not typecheck
function f(int $x): int { return min($x, 2); }
