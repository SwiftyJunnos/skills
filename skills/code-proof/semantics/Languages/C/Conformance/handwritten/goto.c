// goto and labels within a function (C17 6.8.6.1, 6.8.1): forward and
// backward jumps in one block, jumps out of nested blocks, loops and
// switches, a jump from a loop body to a label of an enclosing loop body,
// several gotos to one label, a chain of labels, labels no goto names, a
// cleanup chain of a normalisation routine (a shape floating-point
// emulation code uses), break and continue inside a block holding labels,
// a backward jump over a declaration (re-run: the object is fresh), the
// definite assignment analysis following goto paths, and undefined
// behaviour and abort after a jump.
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>

// Formerly a rejection program.
int was_rejected(int a) {
again:
  if (a > 0) {
    a--;
    goto again;
  }
  return a;
}

// A backward jump as a loop: overflows for a large n.
int32_t sum_to(int32_t n) {
  int32_t i = 0, s = 0;
top:
  if (i >= n) goto done;
  i++;
  s += i;
  goto top;
done:
  return s;
}

// Out of two nested loops; `r` is assigned on the only path to `found`.
int32_t find_pair(int32_t n, int32_t k) {
  int32_t i, j, r;
  for (i = 0; i < n; i++)
    for (j = 0; j < n; j++)
      if (i * j == k) {
        r = i * 100 + j;
        goto found;
      }
  return -1;
found:
  return r;
}

// Forward jumps skipping statements; labels no goto names.
uint32_t skip(uint32_t x, int32_t mode) {
  uint32_t r = x;
  if (mode == 1) goto one;
  if (mode == 2) goto two;
  r *= 3u;
one:
  r += 7u;
two:
unused:
  r ^= 0x55u;
  return r;
}

// A chain of labels on one statement, entered from two gotos.
int32_t chain(int32_t a) {
  int32_t r = 0;
  if (a < 0) goto neg;
  if (a == 0) goto zero;
  r = 1;
  goto out;
neg:
zero:
  r = a - 1;
out:
  return r;
}

// Normalise a 32-bit significand: shift left until bit 31 is set, counting;
// a cleanup label shared by the zero and the normal paths.
typedef struct norm { uint32_t sig; int32_t e; } norm_t;

norm_t normalize(uint32_t sig, int32_t exp) {
  norm_t r;
  if (sig == 0) {
    r.e = 0;
    goto finish;
  }
  while (!(sig & 0x80000000u)) {
    sig <<= 1;
    exp--;
    if (exp < -200) goto underflow;
  }
  r.e = exp;
  goto finish;
underflow:
  sig = 0;
  r.e = -201;
finish:
  r.sig = sig;
  return r;
}

// A goto out of a switch inside a loop, and break/continue in a block that
// holds a label (they belong to the loop).
int32_t scan(int32_t n) {
  int32_t acc = 0;
  for (int32_t i = 0; i < n; i++) {
    if (i == 2) continue;
    if (i == 9) break;
    switch (i % 4) {
    case 3:
      acc += 100;
      goto next;
    default:
      acc += i;
      break;
    }
    acc += 1000;
  next:
    acc += 1;
  }
  return acc;
}

// break and continue after a backward goto inside one loop body.
int32_t retry(int32_t n) {
  int32_t acc = 0, tries;
  for (int32_t i = 0; i < n; i++) {
    tries = 0;
  again:
    tries++;
    if (tries < 3 && (i + tries) % 3 != 0) goto again;
    if (i == 5) continue;
    if (i == 7) break;
    acc += tries * 10 + i;
  }
  return acc;
}

// A goto from a loop body to a label of an enclosing loop's body.
int32_t outer_label(int32_t n) {
  int32_t acc = 0;
  for (int32_t i = 0; i < n; i++) {
    for (int32_t j = 0; j < n; j++) {
      if (j > i) goto next_i;
      acc += j;
    }
    acc += 1000;
  next_i:
    acc += 1;
  }
  return acc;
}

// A backward jump over a declaration with an initializer: each pass
// re-runs it.
int32_t redeclare(int32_t n) {
  int32_t total = 0;
  int32_t k = 0;
loop:
  {
    int32_t fresh = k * 2;
    total += fresh;
  }
  int32_t t = total + 1;
  k++;
  if (k < n) goto loop;
  return t;
}

// Assigned before the backward goto: the analysis follows the jump.
int32_t assigned_on_jump(int32_t n) {
  int32_t x;
  int32_t i = 0;
  x = 1;
back:
  i++;
  if (i < n) {
    x = x * 2;
    goto back;
  }
  return x;
}

// A goto to the end of the function from inside a do-while.
uint64_t digits(uint64_t v) {
  uint64_t n = 0;
  do {
    n++;
    v /= 10u;
    if (n == 5u) goto cap;
  } while (v != 0u);
  return n;
cap:
  return 99u;
}

// Undefined behaviour after a jump; abort on a path reached by a goto.
int32_t after_jump(int32_t a) {
  if (a == 0) goto boom;
  if (a == 1) goto fail;
  return a * 2;
boom:
  return a + 2147483647;
fail:
  abort();
}

// Nested gotos: one block's labels inside another's.
int32_t nested(int32_t a) {
  int32_t r = 0;
  if (a > 10) goto big;
  {
    int32_t k = a;
  inner:
    if (k > 0) {
      r += k;
      k -= 3;
      goto inner;
    }
    if (r > 20) goto big;
  }
  return r;
big:
  return -r;
}

// Formerly a rejection program: a goto out of a
// switch to a label after it.
int switch_out(int x) { switch (x) { case 1: goto out; default: return 0; } out: return 1; }

// A forward goto past a label, a backward goto to it: the definite
// assignment analysis reaches `second` first through the goto.
typedef struct pr { int32_t a; int32_t b; } pr_t;

int32_t forward_then_back(int32_t a) {
  pr_t v;
  v.b = a;
  v.a = 0;
  goto second;
first:
  v.a += 10;
  if (v.b > 3) return v.a + v.b;
second:
  v.b++;
  if (v.b < 2) goto first;
  return v.a;
}

bool flag_goto(bool b) {
  bool r = false;
  if (b) goto yes;
  goto out;
yes:
  r = true;
out:
  return r;
}

// lhl-case: was_rejected [0]
// lhl-case: was_rejected [5]
// lhl-case: was_rejected [-3]
// lhl-case: sum_to [0]
// lhl-case: sum_to [10]
// lhl-case: sum_to [100]
// lhl-case: sum_to [65536]
// lhl-case: find_pair [5, 6]
// lhl-case: find_pair [5, 0]
// lhl-case: find_pair [5, 17]
// lhl-case: find_pair [10, 81]
// lhl-case: skip [1, 0]
// lhl-case: skip [1, 1]
// lhl-case: skip [1, 2]
// lhl-case: skip [4294967295, 0]
// lhl-case: chain [-5]
// lhl-case: chain [0]
// lhl-case: chain [3]
// lhl-case: normalize [0, 5]
// lhl-case: normalize [1, 0]
// lhl-case: normalize [2147483648, 7]
// lhl-case: normalize [3, -180]
// lhl-case: normalize [1, -190]
// lhl-case: scan [0]
// lhl-case: scan [4]
// lhl-case: scan [8]
// lhl-case: scan [20]
// lhl-case: retry [0]
// lhl-case: retry [5]
// lhl-case: retry [6]
// lhl-case: retry [10]
// lhl-case: outer_label [0]
// lhl-case: outer_label [1]
// lhl-case: outer_label [4]
// lhl-case: redeclare [1]
// lhl-case: redeclare [4]
// lhl-case: assigned_on_jump [0]
// lhl-case: assigned_on_jump [1]
// lhl-case: assigned_on_jump [5]
// lhl-case: assigned_on_jump [40]
// lhl-case: digits [0]
// lhl-case: digits [1234]
// lhl-case: digits [99999]
// lhl-case: digits [100000]
// lhl-case: after_jump [0]
// lhl-case: after_jump [1]
// lhl-case: after_jump [2]
// lhl-case: nested [0]
// lhl-case: nested [7]
// lhl-case: nested [10]
// lhl-case: nested [11]
// lhl-case: switch_out [1]
// lhl-case: switch_out [2]
// lhl-case: forward_then_back [0]
// lhl-case: forward_then_back [-3]
// lhl-case: forward_then_back [5]
// lhl-case: flag_goto [true]
// lhl-case: flag_goto [false]
