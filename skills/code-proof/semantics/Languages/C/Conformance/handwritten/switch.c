// switch, case and default (C17 6.8.4.2): fallthrough, break, default in
// the middle or absent, several labels on one statement, enum and other
// constant expressions as labels, a switch on a narrow or wide type (the
// controlling value promoted, each case constant converted to it), nested
// switches, switches in loops with break and continue, a return from a case,
// an out-parameter call in the controlling expression.
#include <stdint.h>
#include <stdbool.h>

enum month { JAN = 1, FEB, MAR, APR, MAY, JUN, JUL, AUG, SEP, OCT, NOV, DEC };
typedef enum { OP_ADD, OP_SUB, OP_MUL = 8, OP_DIV } op_t;
#define K_BIG 0x100000000L

// Formerly a rejection program.
int was_rejected(int a) {
  switch (a) {
  case 1:
    return 2;
  default:
    return 0;
  }
}

// The controlling value is promoted to int: 257 is a distinct, unreachable label.
int promoted_u8(unsigned char c) { switch (c) { case 1: return 1; case 257: return 2; default: return 0; } }

int days_in_month(int m, bool leap) {
  switch (m) {
    case FEB:
      return leap ? 29 : 28;
    case APR: case JUN: case SEP: case NOV:
      return 30;
    case JAN: case MAR: case MAY: case JUL: case AUG: case OCT: case DEC:
      return 31;
    default:
      return -1;
  }
}

int fall(int x) {
  int r = 0;
  switch (x) {
    case 1: r += 1;
    case 2: r += 10;
    case 3: r += 100; break;
    case 4: r += 1000;
    default: r += 10000;
    case 5: r += 100000;
  }
  return r;
}

int no_default(int x) {
  int r = 7;
  switch (x) { case -1: r = 1; break; case 0: r = 2; }
  return r;
}

int empty_switch(int x) {
  switch (x) { }
  switch (x) default: x++;
  return x;
}

int apply(op_t op, int a, int b) {
  switch (op) {
    case OP_ADD: return a + b;
    case OP_SUB: return a - b;
    case OP_MUL: return a * b;
    case OP_DIV: if (b == 0) return 0; return a / b;
    default: return -1;
  }
}

int wide(long x) {
  switch (x) {
    case K_BIG: return 1;
    case K_BIG + 1: return 2;
    case -1: return 3;
    case 0: return 4;
    default: return 5;
  }
}

int narrow_u8(uint8_t c) {
  switch (c) {
    case 0: return 0;
    case 255: return 1;
    case 64 + 1: return 2;
    default: return 3;
  }
}

int unsigned_switch(unsigned u) {
  switch (u) {
    case -1: return 1;
    case 0x80000000u: return 2;
    case 1 << 4: return 3;
    default: return 0;
  }
}

int nested(int a, int b) {
  int r = 0;
  switch (a) {
    case 0:
      switch (b) {
        case 0: r = 1; break;
        case 1: r = 2;
        default: r += 3;
      }
      r += 10;
      break;
    case 1: {
      int t = b * 2;
      switch (t) { case 2: r = 50; break; default: r = t; }
      break;
    }
    default:
      r = -1;
  }
  return r;
}

int in_loop(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    switch (i % 5) {
      case 0: continue;
      case 1: s += 10; break;
      case 2:
        switch (i) { case 2: s += 100; break; default: s += 1000; continue; }
        break;
      case 3:
        if (i > 10) break;
        s += 3;
      default: s++;
    }
    s += 1;
  }
  return s;
}

int while_switch(int n) {
  int steps = 0;
  while (n != 1) {
    switch (n & 1) {
      case 0: n = n / 2; break;
      default: n = 3 * n + 1; break;
    }
    steps++;
    if (steps > 1000) break;
  }
  return steps;
}

int do_switch(int n) {
  int s = 0;
  do {
    n--;
    switch (n + 1) {
      case 3: s += 3; continue;
      case 2: s += 20; break;
      default: s += 100;
    }
    s += 1000;
  } while (n > 0);
  return s;
}

int loop_in_case(int x) {
  int s = 0;
  switch (x) {
    case 1:
      for (int i = 0; i < 4; i++) { if (i == 2) break; s += i + 1; }
      s += 10;
      break;
    case 2:
      while (1) { s++; if (s > 5) break; }
    default:
      s += 100;
  }
  return s;
}

int overflow_in_case(int x) {
  switch (x) {
    case 1: return x + 2147483647;
    default: return x;
  }
}

int ub_in_selector(int x) {
  switch (x * 2) { case 4: return 1; default: return 0; }
}

void classify(int x, int *kind) {
  switch (x) { case 0: *kind = 0; break; case 1: case 2: *kind = 1; break; default: *kind = 2; }
}

int out_param_switch(int x) {
  int k = 9;
  classify(x, &k);
  switch (k) { case 0: return 100; case 1: return 200; default: return k; }
}

int tag(int *p) { *p = *p + 1; return *p; }

int out_call_selector(int x) {
  int c = x;
  switch (tag(&c)) { case 1: return 10; case 2: return 20; default: return 0; }
}

int assigned_in_all(int x) {
  int y;
  switch (x) { case 0: y = 1; break; case 1: y = 2; break; default: y = 3; }
  return y;
}

int bool_switch(bool b) {
  switch (b) { case 0: return 10; case 1: return 20; }
  return 30;
}

enum month next_month(enum month m) {
  switch (m) {
    case DEC: return JAN;
    default: return m + 1;
  }
}

// lhl-case: was_rejected [1]
// lhl-case: was_rejected [2]
// lhl-case: promoted_u8 [1]
// lhl-case: promoted_u8 [255]
// lhl-case: days_in_month [2,false]
// lhl-case: days_in_month [2,true]
// lhl-case: days_in_month [4,false]
// lhl-case: days_in_month [12,false]
// lhl-case: days_in_month [13,false]
// lhl-case: days_in_month [0,true]
// lhl-case: fall [1]
// lhl-case: fall [2]
// lhl-case: fall [3]
// lhl-case: fall [4]
// lhl-case: fall [5]
// lhl-case: fall [6]
// lhl-case: fall [-2147483648]
// lhl-case: no_default [-1]
// lhl-case: no_default [0]
// lhl-case: no_default [1]
// lhl-case: empty_switch [3]
// lhl-case: empty_switch [2147483647]
// lhl-case: apply [0,3,4]
// lhl-case: apply [1,3,4]
// lhl-case: apply [8,3,4]
// lhl-case: apply [9,12,4]
// lhl-case: apply [9,12,0]
// lhl-case: apply [2,1,1]
// lhl-case: apply [8,2147483647,2]
// lhl-case: wide [4294967296]
// lhl-case: wide [4294967297]
// lhl-case: wide [-1]
// lhl-case: wide [0]
// lhl-case: wide [4294967295]
// lhl-case: narrow_u8 [0]
// lhl-case: narrow_u8 [255]
// lhl-case: narrow_u8 [65]
// lhl-case: narrow_u8 [1]
// lhl-case: unsigned_switch [4294967295]
// lhl-case: unsigned_switch [2147483648]
// lhl-case: unsigned_switch [16]
// lhl-case: unsigned_switch [17]
// lhl-case: nested [0,0]
// lhl-case: nested [0,1]
// lhl-case: nested [0,2]
// lhl-case: nested [1,1]
// lhl-case: nested [1,7]
// lhl-case: nested [2,0]
// lhl-case: in_loop [0]
// lhl-case: in_loop [3]
// lhl-case: in_loop [8]
// lhl-case: in_loop [20]
// lhl-case: while_switch [1]
// lhl-case: while_switch [6]
// lhl-case: while_switch [27]
// lhl-case: do_switch [0]
// lhl-case: do_switch [3]
// lhl-case: do_switch [5]
// lhl-case: loop_in_case [1]
// lhl-case: loop_in_case [2]
// lhl-case: loop_in_case [3]
// lhl-case: overflow_in_case [1]
// lhl-case: overflow_in_case [2]
// lhl-case: ub_in_selector [2]
// lhl-case: ub_in_selector [1073741824]
// lhl-case: out_param_switch [0]
// lhl-case: out_param_switch [2]
// lhl-case: out_param_switch [5]
// lhl-case: out_call_selector [0]
// lhl-case: out_call_selector [1]
// lhl-case: out_call_selector [5]
// lhl-case: assigned_in_all [0]
// lhl-case: assigned_in_all [1]
// lhl-case: assigned_in_all [7]
// lhl-case: bool_switch [false]
// lhl-case: bool_switch [true]
// lhl-case: next_month [12]
// lhl-case: next_month [3]
