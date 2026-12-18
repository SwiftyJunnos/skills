// expect-reject: a backtick
function f(int $a): int { $s = `ls`; return $a; }
