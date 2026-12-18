// expect-reject: a double-quoted string
function f(int $a): int { if ($a < 0) { throw new Exception("neg"); } return $a; }
