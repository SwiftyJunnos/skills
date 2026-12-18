// expect-reject: does not typecheck
function f(int $i): int { $t = tuple(1, 2); return $t[$i]; }
