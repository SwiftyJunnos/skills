// Control flow: if/else, while, do-while, for, break, continue, void, std::abort.
#include <cstdint>
#include <cstdlib>

int32_t sum_odd(int32_t n) {
  int32_t acc = 0;
  for (int32_t i = 0; i < n; i++) {
    if ((i & 1) == 0) continue;
    if (i > 10) break;
    acc += i;
  }
  return acc;
}

int32_t collatz_steps(int32_t n) {
  if (n <= 0) std::abort();
  int32_t steps = 0;
  while (n != 1) {
    if ((n & 1) == 0) {
      n /= 2;
    } else {
      n = 3 * n + 1;
    }
    steps++;
  }
  return steps;
}

int32_t do_count(int32_t n) {
  int32_t c = 0;
  do {
    c++;
    n--;
  } while (n > 0);
  return c;
}

void maybe_abort(bool die) {
  if (die) abort();
}

// lhl-case: sum_odd [0]
// lhl-case: sum_odd [6]
// lhl-case: sum_odd [100]
// lhl-case: collatz_steps [1]
// lhl-case: collatz_steps [6]
// lhl-case: collatz_steps [0]
// lhl-case: do_count [0]
// lhl-case: do_count [5]
// lhl-case: maybe_abort [false]
// lhl-case: maybe_abort [true]
