// if/else, while, for (with comma lists), break, continue, && and || short-circuit,
// the conditional, void functions, throw.
use namespace HH\Lib\C;

function classify(int $x): int {
  if ($x < 0) {
    return -1;
  } else if ($x === 0) {
    return 0;
  } else {
    return 1;
  }
}

function guard(vec<int> $v, int $i): bool {
  return $i < C\count($v) && $v[$i] > 0;
}

function guard_or(vec<int> $v, int $i): bool {
  return $i >= C\count($v) || $v[$i] > 0;
}

function both(vec<int> $v, int $i): bool {
  return $v[$i] > 0 && $i < C\count($v);
}

function loops(int $n): (int, int) {
  $a = 0;
  $b = 0;
  for ($i = 0, $j = $n; $i < $j; $i++, $j--) {
    if ($i === 2) {
      continue;
    }
    $a += $i;
    $b += $j;
  }
  return tuple($a, $b);
}

function first_neg(vec<int> $v): int {
  $k = 0;
  for (;;) {
    if ($k >= C\count($v)) {
      return -1;
    }
    if ($v[$k] < 0) {
      break;
    }
    $k++;
  }
  return $k;
}

function check(int $x): void {
  if ($x < 0) {
    throw new RuntimeException('negative');
  }
  if ($x > 100) {
    throw new OutOfRangeException('big');
  }
}

function checked(int $x): int {
  check($x);
  return $x;
}

function nothing(): void {
  return;
}

function fail(int $k): bool {
  if ($k === 0) {
    throw new Exception('zero');
  }
  if ($k === 1) {
    throw new LogicException('one');
  }
  if ($k === 2) {
    throw new DomainException('two');
  }
  if ($k === 3) {
    throw new LengthException('three');
  }
  if ($k === 4) {
    throw new RangeException('four');
  }
  if ($k === 5) {
    throw new UnexpectedValueException('five');
  }
  if ($k === 6) {
    throw new OverflowException('six');
  }
  if ($k === 7) {
    throw new UnderflowException();
  }
  throw new OutOfBoundsException('other');
}

function not_and(bool $a, bool $b): (bool, bool, bool) {
  return tuple(!$a, !($a && $b), !$a || !$b);
}

function spin(): int {
  $x = 0;
  while (true) {
    $x++;
  }
  return $x;
}

// lhl-case: classify [-5]
// lhl-case: classify [0]
// lhl-case: classify [9223372036854775807]
// lhl-case: guard [[1, 2], 5]
// lhl-case: guard [[1, -2], 1]
// lhl-case: guard [[1, 2], 1]
// lhl-case: guard_or [[1, 2], 5]
// lhl-case: guard_or [[1, -2], 1]
// lhl-case: both [[1, 2], 5]
// lhl-case: both [[1, 2], 1]
// lhl-case: loops [10]
// lhl-case: loops [0]
// lhl-case: first_neg [[1, 2, -3, 4]]
// lhl-case: first_neg [[1, 2]]
// lhl-case: checked [5]
// lhl-case: checked [-5]
// lhl-case: checked [500]
// lhl-case: nothing []
// lhl-case: fail [0]
// lhl-case: fail [1]
// lhl-case: fail [2]
// lhl-case: fail [3]
// lhl-case: fail [4]
// lhl-case: fail [5]
// lhl-case: fail [6]
// lhl-case: fail [7]
// lhl-case: fail [8]
// lhl-case: not_and [true, false]
// lhl-case: not_and [true, true]
// lhl-case: spin []
