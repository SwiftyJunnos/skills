// Assignments inside the operands of && and || in a controlling expression:
// C17 6.5.13p4 / 6.5.14p4 sequence the left operand before the right, and
// the right is evaluated only if the left does not decide the result. A
// broken-down-time comparison computes each field's difference and stops
// at the first that is not zero.
#include <stdint.h>
#include <stdlib.h>

struct when { int32_t year, mon, day, hour, min, sec; };

// The first non-zero difference, field by field.
static int32_t when_cmp(const struct when *a, const struct when *b) {
  int32_t r;
  if ((r = a->year - b->year) == 0 && (r = a->mon - b->mon) == 0 && (r = a->day - b->day) == 0 &&
      (r = a->hour - b->hour) == 0 && (r = a->min - b->min) == 0)
    r = a->sec - b->sec;
  return r;
}

int32_t compare(struct when a, struct when b) {
  return when_cmp(&a, &b);
}

// || : the right operand's assignment runs only when the left is false.
int32_t first_set(int32_t a, int32_t b, int32_t c) {
  int32_t which = 0, v = -1;
  if ((v = a) != 0 || ((which = 1) == 0 && 0) || (v = b) != 0 || (v = c) != 0) {
    return v * 10 + which;
  }
  return -which;
}

// A later right operand that would overflow is not evaluated when an
// earlier left operand decides (no ub), and is when it does not (ub).
int32_t guarded_mul(int32_t a, int32_t b) {
  int32_t p = 0;
  if (b != 0 && (p = a * b) > 100) return p;
  return p - 1;
}

// A call in the right operand's assigned value: abort only if evaluated.
static int32_t must_pos(int32_t x) {
  if (x < 0) abort();
  return x;
}

int32_t lazy_abort(int32_t a, int32_t b) {
  int32_t q = 7;
  if (a > 0 || (q = must_pos(b)) > 3) return q;
  return -q;
}

// In a loop condition: both assignments run before every test that reaches
// them; the left's value read in the right operand (sequenced).
int32_t walk(int32_t n) {
  int32_t i = 0, d = 0, s = 0;
  while ((d = n % 10) != 9 && (n = n / 10 + d) > 0) {
    s += d;
    i++;
    if (i > 50) break;
  }
  return s * 1000 + n;
}

// In a for condition, || inside &&, and the definite assignment of the
// left operand's object read in the body.
int32_t scan(int32_t a, int32_t b) {
  int32_t x, y = 0, k;
  for (k = 0; (x = a - k) > 0 && ((y = b - k) > 0 || k < 2); k++) {
    if (x < y) return x * 100 + k;
  }
  return y * 100 + k;
}

// Into a field and an array element; the assigned object named in the
// other operand.
struct acc { int32_t lo, hi; };

int32_t split_test(int32_t v) {
  struct acc s = { 0, 0 };
  int32_t t[2] = { 0, 0 };
  if ((s.lo = v & 255) > 16 && (t[1] = s.lo + (v >> 8)) > 20) return t[1] * 1000 + s.lo;
  return t[1] - s.lo;
}

// A uint8_t object: the value of the assignment is the stored one.
int32_t narrow_or(int32_t a, int32_t b) {
  uint8_t c = 1;
  int32_t n = 0;
  if ((c = a) == 0 || (c = b) == 0) n = 1;
  return n * 1000 + c;
}

// Formerly a rejection program.
int and_right(int a, int b) {
  int x = 0;
  if (a > 0 && (x = b) > 2) return x;
  return 0;
}

// lhl-case: compare [[2024,1,1,0,0,0],[2024,1,1,0,0,0]]
// lhl-case: compare [[2024,1,1,0,0,5],[2024,1,1,0,0,0]]
// lhl-case: compare [[2024,1,1,0,3,5],[2024,1,1,0,0,0]]
// lhl-case: compare [[2024,1,1,2,0,5],[2024,1,1,0,0,0]]
// lhl-case: compare [[2024,1,4,0,0,0],[2024,1,1,9,9,9]]
// lhl-case: compare [[2024,2,1,0,0,0],[2024,5,1,0,0,0]]
// lhl-case: compare [[1900,2,1,0,0,0],[2024,5,1,0,0,0]]
// lhl-case: compare [[-2147483648,1,1,0,0,0],[1,1,1,0,0,0]]
// lhl-case: compare [[0,-2147483648,1,0,0,0],[0,1,1,0,0,0]]
// lhl-case: compare [[0,1,1,0,0,-2147483648],[0,1,1,0,0,1]]
// lhl-case: compare [[1,-2147483648,1,0,0,0],[0,1,1,0,0,0]]
// lhl-case: first_set [5,6,7]
// lhl-case: first_set [0,6,7]
// lhl-case: first_set [0,0,7]
// lhl-case: first_set [0,0,0]
// lhl-case: guarded_mul [2147483647,0]
// lhl-case: guarded_mul [2147483647,2]
// lhl-case: guarded_mul [10,11]
// lhl-case: guarded_mul [10,10]
// lhl-case: lazy_abort [1,-1]
// lhl-case: lazy_abort [0,-1]
// lhl-case: lazy_abort [0,5]
// lhl-case: lazy_abort [0,2]
// lhl-case: walk [0]
// lhl-case: walk [9]
// lhl-case: walk [12345]
// lhl-case: walk [77]
// lhl-case: walk [2147483647]
// lhl-case: scan [5,9]
// lhl-case: scan [9,5]
// lhl-case: scan [3,0]
// lhl-case: scan [0,4]
// lhl-case: scan [-2147483647,4]
// lhl-case: split_test [1000]
// lhl-case: split_test [17]
// lhl-case: split_test [5]
// lhl-case: split_test [2147483647]
// lhl-case: narrow_or [256,3]
// lhl-case: narrow_or [3,256]
// lhl-case: narrow_or [3,4]
// lhl-case: and_right [1,5]
// lhl-case: and_right [0,5]
// lhl-case: and_right [1,1]
