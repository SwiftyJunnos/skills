// Tuples: returned from functions, destructured with list(), indexed by literal.
use namespace HH\Lib\{C, Vec};

function cut(vec<int> $v, int $at): (vec<int>, vec<int>, int) {
  return tuple(Vec\slice($v, 0, $at), Vec\slice($v, $at), C\count($v));
}

function swap(int $a, ?int $b): (?int, int) {
  return tuple($b, $a);
}

function unpack3(vec<int> $v): int {
  list($l, $r, $n) = cut($v, 1);
  $t = cut($l, 0);
  return C\count($l) + C\count($r) + $n + $t[2];
}

function relist(int $a): (int, bool, ?int) {
  list($x, $y) = swap($a, null);
  return tuple($y, $x === null, $x);
}

function pair_copy(vec<int> $v): (vec<int>, vec<int>) {
  $p = tuple($v, $v);
  list($a, $b) = $p;
  $a[] = 1;
  return tuple($a, $p[1]);
}

// lhl-case: cut [[1, 2, 3], 1]
// lhl-case: cut [[1, 2, 3], 3]
// lhl-case: cut [[1, 2, 3], -1]
// lhl-case: swap [1, null]
// lhl-case: swap [1, 2]
// lhl-case: unpack3 [[4, 5, 6]]
// lhl-case: unpack3 [[]]
// lhl-case: relist [7]
// lhl-case: pair_copy [[9]]
