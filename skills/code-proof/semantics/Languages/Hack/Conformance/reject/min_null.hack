// expect-reject: an argument of min of type ?int
function f(?int $x): int { return (int)min($x, 2); }
