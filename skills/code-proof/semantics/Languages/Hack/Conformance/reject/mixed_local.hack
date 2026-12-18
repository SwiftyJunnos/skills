// expect-reject: a local holding values of different types
function f(bool $b): int { $x = 1; if ($b) { $x = true; } return 1; }
