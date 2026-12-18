// expect-reject: closures
function f(): int { $g = () ==> 1; return 1; }
