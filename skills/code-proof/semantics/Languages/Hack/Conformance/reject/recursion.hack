// expect-reject: recursion
function even(int $n): bool { return $n === 0 ? true : odd($n - 1); }
function odd(int $n): bool { return $n === 0 ? false : even($n - 1); }
