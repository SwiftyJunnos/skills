// expect-reject: token outside the slice: Inout
function f(inout int $x): void { $x = 1; }
