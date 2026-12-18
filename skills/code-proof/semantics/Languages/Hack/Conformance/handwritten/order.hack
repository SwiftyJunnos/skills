// Evaluation order: left to right, operands before the operation, arguments
// before the call; `$v[i] = e` evaluates i, then e, then checks the bounds;
// Vec\slice checks its length before its offset.
use namespace HH\Lib\Vec;

function boom(int $k): int {
  if ($k === 1) {
    throw new InvalidArgumentException('one');
  }
  if ($k === 2) {
    throw new RuntimeException('two');
  }
  return $k;
}

function add_order(): int {
  return boom(1) + boom(2);
}

function vec_order(): vec<int> {
  return vec[boom(3), boom(2), boom(1)];
}

function store_order(vec<int> $v): vec<int> {
  $v[boom(2)] = boom(1);
  return $v;
}

function store_oob(vec<int> $v): vec<int> {
  $v[5] = boom(2);
  return $v;
}

function append_order(vec<int> $v): vec<int> {
  $v[] = boom(1);
  return $v;
}

function index_order(vec<int> $v): int {
  return $v[5] + boom(2);
}

function index_inner(vec<int> $v): int {
  return $v[5 + boom(2)];
}

function slice_order(vec<int> $v): vec<int> {
  return Vec\slice($v, -9, -1);
}

function args_order(): vec<int> {
  return Vec\slice(vec[boom(3)], boom(2), boom(1));
}

function cond_order(bool $b): int {
  return $b ? boom(1) : boom(2);
}

function tuple_order(): (int, int) {
  return tuple(boom(5), boom(2));
}

// lhl-case: add_order []
// lhl-case: vec_order []
// lhl-case: store_order [[1]]
// lhl-case: store_oob [[1]]
// lhl-case: append_order [[1]]
// lhl-case: index_order [[1]]
// lhl-case: index_inner [[1]]
// lhl-case: slice_order [[1, 2, 3]]
// lhl-case: args_order []
// lhl-case: cond_order [true]
// lhl-case: cond_order [false]
// lhl-case: tuple_order []
