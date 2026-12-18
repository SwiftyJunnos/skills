// expect-reject: an argument of min of type vec<int>
function f(vec<int> $v): int { return (int)min($v, 2); }
