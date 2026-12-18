// expect-reject: a call of a function outside the slice: Vec
use namespace HH\Lib\Vec;
function f(vec<int> $v): vec<int> { return Vec\reverse($v); }
