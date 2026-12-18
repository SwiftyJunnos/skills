// expect-reject: foreach
function f(vec<int> $v): int { $t = 0; foreach ($v as $x) { $t += $x; } return $t; }
