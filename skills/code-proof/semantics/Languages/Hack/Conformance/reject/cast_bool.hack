// expect-reject: a cast other than (int)min
function f(bool $b): int { return (int)$b; }
