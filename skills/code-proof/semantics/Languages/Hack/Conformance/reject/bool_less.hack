// expect-reject: does not typecheck
function f(bool $a, bool $b): bool { return $a === $b && $a < $b; }
