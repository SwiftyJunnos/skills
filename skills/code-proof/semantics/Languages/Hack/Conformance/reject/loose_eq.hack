// expect-reject: token outside the slice: EqualEqual
function f(?int $x): bool { return $x == null; }
