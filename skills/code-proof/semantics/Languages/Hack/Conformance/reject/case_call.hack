// expect-reject: does not typecheck
function Foo(): int { return 1; }
function f(): int { return foo(); }
