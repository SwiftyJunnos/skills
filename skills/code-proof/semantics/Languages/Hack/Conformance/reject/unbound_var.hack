// expect-reject: does not typecheck
function f(bool $b): int { if ($b) { $z = 1; } return $z; }
