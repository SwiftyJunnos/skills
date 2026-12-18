// ?int: null or an int; === and !== compare without coercion; the typechecker's
// null refinement lets a tested ?int be used as an int.

function is_null_strict(?int $x): (bool, bool) {
  return tuple($x === null, $x !== null);
}

function or_default(?int $x, int $d): int {
  if ($x === null) {
    return $d;
  }
  return $x + 1;
}

function pick(bool $b, int $x): ?int {
  return $b ? $x : null;
}

function later(int $n): ?int {
  $r = null;
  if ($n > 0) {
    $r = $n;
  }
  return $r;
}

function chain(?int $a, ?int $b): ?int {
  $c = $a;
  if ($c === null) {
    $c = $b;
  }
  return $c;
}

function count_down(int $n): int {
  $cur = $n;
  $steps = 0;
  while ($cur !== null) {
    $steps++;
    $cur = $cur > 0 ? $cur - 1 : null;
  }
  return $steps;
}

function same_null(?int $a, ?int $b): bool {
  return $a === $b;
}

// lhl-case: is_null_strict [null]
// lhl-case: is_null_strict [0]
// lhl-case: or_default [null, 5]
// lhl-case: or_default [9223372036854775807, 5]
// lhl-case: or_default [0, 5]
// lhl-case: pick [true, 3]
// lhl-case: pick [false, 3]
// lhl-case: later [0]
// lhl-case: later [4]
// lhl-case: chain [null, null]
// lhl-case: chain [null, 2]
// lhl-case: chain [1, 2]
// lhl-case: count_down [3]
// lhl-case: count_down [-1]
// lhl-case: same_null [null, null]
// lhl-case: same_null [null, 0]
// lhl-case: same_null [0, 0]
