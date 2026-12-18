// expect-reject: a vec element of type ?int
use namespace HH\Lib\C;
function f(?int $x): int { $v = vec[]; $v[] = $x; return C\count($v); }
