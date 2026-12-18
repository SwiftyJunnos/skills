// expect-reject: an exception message other than a plain single-quoted literal
function f(int $x): int { throw new Exception('a\\b'); }
