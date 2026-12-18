// int is 64-bit two's complement and wraps (HHVM: PHP_INT_MAX + 1 === PHP_INT_MIN).

function add(int $a, int $b): int {
  return $a + $b;
}

function sub(int $a, int $b): int {
  return $a - $b;
}

function negate(int $a): int {
  return -$a;
}

function bump(int $a): int {
  $a++;
  ++$a;
  $a += 10;
  $a--;
  $a -= 3;
  --$a;
  return $a;
}

function consts(): (int, int, int, int) {
  return tuple(\PHP_INT_MAX, \PHP_INT_MIN, PHP_INT_MAX + 1, -PHP_INT_MIN);
}

function cmp(int $a, int $b): (bool, bool, bool, bool, bool, bool) {
  return tuple($a < $b, $a <= $b, $a > $b, $a >= $b, $a === $b, $a !== $b);
}

function smallest(int $a, int $b, int $c): int {
  return (int)min($a, $b, $c);
}

function nested(int $a): int {
  return -(-($a - 1) + 1) - -1;
}

function literal_max(): int {
  return 9223372036854775807;
}

function literal_min(): int {
  return -9223372036854775807 - 1;
}

// lhl-case: add [1, 2]
// lhl-case: add [9223372036854775807, 1]
// lhl-case: add [-9223372036854775808, -1]
// lhl-case: add [9223372036854775807, 9223372036854775807]
// lhl-case: sub [-9223372036854775808, 1]
// lhl-case: sub [0, -9223372036854775808]
// lhl-case: sub [5, 7]
// lhl-case: negate [-9223372036854775808]
// lhl-case: negate [5]
// lhl-case: negate [0]
// lhl-case: bump [9223372036854775800]
// lhl-case: bump [-9223372036854775808]
// lhl-case: consts []
// lhl-case: cmp [1, 2]
// lhl-case: cmp [2, 2]
// lhl-case: cmp [-9223372036854775808, 9223372036854775807]
// lhl-case: smallest [3, 1, 2]
// lhl-case: smallest [-9223372036854775808, 0, 9223372036854775807]
// lhl-case: nested [-9223372036854775808]
// lhl-case: nested [7]
// lhl-case: literal_max []
// lhl-case: literal_min []
