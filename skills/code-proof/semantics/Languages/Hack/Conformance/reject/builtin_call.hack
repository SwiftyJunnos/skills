// expect-reject: a call of a function outside the slice: count
function f(vec<int> $v): int { return count($v); }
