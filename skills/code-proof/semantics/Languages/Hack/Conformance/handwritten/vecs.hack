// vec<int> is a value: assignment and passing copy (observationally); indexing
// and element stores check bounds (OutOfBoundsException); Vec\slice, Vec\concat,
// C\count from the HSL.
use namespace HH\Lib\{C, Vec};

function poke(vec<int> $v): vec<int> {
  $v[0] = 99;
  $v[] = 7;
  return $v;
}

function copies(vec<int> $a): (vec<int>, vec<int>, vec<int>, vec<int>) {
  $b = $a;
  $b[0] = 99;
  $b[] = 30;
  $c = Vec\slice($a, 0, 1);
  $c[0] = 88;
  $d = poke($a);
  return tuple($a, $b, $c, $d);
}

function get(vec<int> $v, int $i): int {
  return $v[$i];
}

function put(vec<int> $v, int $i, int $x): vec<int> {
  $v[$i] = $x;
  return $v;
}

function slice2(vec<int> $v, int $off): vec<int> {
  return Vec\slice($v, $off);
}

function slice3(vec<int> $v, int $off, ?int $len): vec<int> {
  return Vec\slice($v, $off, $len);
}

function cat(vec<int> $a, vec<int> $b): (vec<int>, int, bool) {
  $c = Vec\concat($a, $b, vec[], $a);
  return tuple($c, C\count($c), $c === Vec\concat($a, $b, $a));
}

function equal(vec<int> $a, vec<int> $b): (bool, bool) {
  return tuple($a === $b, $a !== $b);
}

function sum(vec<int> $v): int {
  $t = 0;
  for ($k = 0; $k < C\count($v); $k++) {
    $t += $v[$k];
  }
  return $t;
}

function build(int $n): vec<int> {
  $v = vec[];
  $i = 0;
  while (true) {
    if ($i >= $n) {
      break;
    }
    $i++;
    if ($i === 3) {
      continue;
    }
    $v[] = $i === 4 ? -$i : $i;
  }
  return $v;
}

function literal(int $a): vec<int> {
  return vec[$a, $a + 1, -$a, \PHP_INT_MIN];
}

// lhl-case: copies [[10, 20]]
// lhl-case: copies [[1]]
// lhl-case: copies [[]]
// lhl-case: get [[0, 1], 1]
// lhl-case: get [[0, 1], 2]
// lhl-case: get [[0, 1], -1]
// lhl-case: get [[], 0]
// lhl-case: get [[0, 1], 9223372036854775807]
// lhl-case: put [[0, 1], 1, 5]
// lhl-case: put [[0, 1], 2, 5]
// lhl-case: put [[0, 1], -1, 5]
// lhl-case: slice2 [[1, 2, 3], 1]
// lhl-case: slice2 [[1, 2, 3], -2]
// lhl-case: slice2 [[1, 2, 3], 3]
// lhl-case: slice2 [[1, 2, 3], 4]
// lhl-case: slice2 [[1, 2, 3], -3]
// lhl-case: slice2 [[1, 2, 3], -4]
// lhl-case: slice2 [[1, 2, 3], -9223372036854775808]
// lhl-case: slice3 [[1, 2, 3], 1, null]
// lhl-case: slice3 [[1, 2, 3], 1, 1]
// lhl-case: slice3 [[1, 2, 3], 1, 0]
// lhl-case: slice3 [[1, 2, 3], 1, -1]
// lhl-case: slice3 [[1, 2, 3], -9, -1]
// lhl-case: slice3 [[1, 2, 3], 2, 9223372036854775807]
// lhl-case: slice3 [[1, 2, 3], 9223372036854775807, 1]
// lhl-case: cat [[1], [2, 3]]
// lhl-case: cat [[], []]
// lhl-case: equal [[1, 2], [1, 2]]
// lhl-case: equal [[1, 2], [2, 1]]
// lhl-case: equal [[], []]
// lhl-case: sum [[1, 2, 3]]
// lhl-case: sum [[9223372036854775807, 1]]
// lhl-case: sum [[]]
// lhl-case: build [5]
// lhl-case: build [0]
// lhl-case: literal [9223372036854775807]
