// Programs that were rejection programs before the integer types and << were
// in the slice, now translated; their cases include the undefined ones.

int lshift(int a) {
  return 1 << a;
}

int lshift_assign(int a) {
  int x = 1;
  x <<= a;
  return x;
}

long same_long(long a) {
  return a;
}

unsigned dec_unsigned(unsigned a) {
  return a - 1;
}

// lhl-case: lshift [0]
// lhl-case: lshift [30]
// lhl-case: lshift [31]
// lhl-case: lshift [32]
// lhl-case: lshift [-1]
// lhl-case: lshift_assign [30]
// lhl-case: lshift_assign [31]
// lhl-case: lshift_assign [32]
// lhl-case: same_long [-9223372036854775808]
// lhl-case: same_long [9223372036854775807]
// lhl-case: dec_unsigned [0]
// lhl-case: dec_unsigned [4294967295]
