// The integer typedef names of <stddef.h> and <stdint.h> beyond the exact-
// width ones: ptrdiff_t, intptr_t, uintptr_t, intmax_t, uintmax_t. On the
// pinned target (x86-64 LP64, checked against the headers' declarations)
// they are long and unsigned long; no pointer meaning is involved, they are
// used as integers. `ssize_t` is POSIX, declared by none of the admitted
// headers under -std=c17: a program declares its own (`typedef long ssize_t;`).
#include <stddef.h>
#include <stdint.h>

typedef long ssize_t;

ptrdiff_t diff(ptrdiff_t a, ptrdiff_t b) {
  return a - b;
}

uintptr_t align_up(uintptr_t x, uintptr_t a) {
  return (x + a - 1) & ~(a - 1);
}

intptr_t half(intptr_t x) {
  return x / 2;
}

intmax_t widen(int32_t a, int32_t b) {
  return (intmax_t)a * b;
}

uintmax_t wrap(uintmax_t a) {
  return a + 1;
}

ssize_t neg(ssize_t a) {
  return -a;
}

int64_t sizes(void) {
  return (int64_t)(sizeof(ptrdiff_t) + sizeof(intptr_t) + sizeof(uintptr_t) + sizeof(intmax_t)
                   + sizeof(uintmax_t) + sizeof(ssize_t));
}

// lhl-case: diff [5,7]
// lhl-case: diff [-9223372036854775808,1]
// lhl-case: align_up [13,8]
// lhl-case: align_up [18446744073709551615,2]
// lhl-case: half [-7]
// lhl-case: widen [-2147483648,-2147483648]
// lhl-case: wrap [18446744073709551615]
// lhl-case: neg [-9223372036854775808]
// lhl-case: neg [3]
// lhl-case: sizes []

// Formerly a rejection program (ptrdiff_t was outside the slice), now
// translated.
ptrdiff_t f(ptrdiff_t a) {
  return a;
}

// lhl-case: f [-1]
