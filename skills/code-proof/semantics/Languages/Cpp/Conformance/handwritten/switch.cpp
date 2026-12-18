// switch ([stmt.switch]): fallthrough, default anywhere or absent, break,
// return, [[fallthrough]], continue of an enclosing loop, nested switches and
// loops, conditions of every integer width, of enums and chars, case constants
// converted to the promoted condition, and falling off the end of a
// non-void function after a switch (undefined).
#include <cstdint>
#include <cstdlib>

enum class Op : uint8_t { Add, Sub, Mul, Div };
enum Level { Low = 1, Mid = 2, High = 4 };

int32_t classify(int32_t x) {
  int32_t r = 0;
  switch (x) {
    case 0:
      r += 1;                 // falls through
    case 1:
      r += 10;
      break;
    case 2:
    case 3:
      r += 100;
      [[fallthrough]];
    default:
      r += 1000;
      break;
    case -5:
      r = -5;
  }
  return r;
}

int32_t no_default(int32_t x) {
  int32_t r = 7;
  switch (x) {
    case 1: r = 11; break;
    case 2: r = 22; break;
  }
  return r;
}

int32_t default_first(int32_t x) {
  int32_t r = 0;
  switch (x) {
    default: r += 1;
    case 5: r += 2;
    case 6: r += 4; break;
    case 7: r += 8;
  }
  return r;
}

int32_t returns(uint8_t x) {
  switch (x) {
    case 0: return 100;
    case 255: return 200;
    default: return x;
  }
}

int32_t calc(Op op, int32_t a, int32_t b) {
  switch (op) {
    case Op::Add: return a + b;
    case Op::Sub: return a - b;
    case Op::Mul: return a * b;
    case Op::Div: return a / b;
  }
  return -1;
}

int32_t calc_code(int32_t code, int32_t a, int32_t b) {
  return calc(static_cast<Op>(code), a, b);
}

// A switch covering every enumerator without default: clang does not require a
// return after it; falling off the end of the function is undefined.
int32_t level_weight(Level l) {
  switch (l) {
    case Low: return 10;
    case Mid: return 20;
    case High: return 40;
  }
}

int32_t level_code(int32_t k) {
  Level l = Low;
  if (k == 1) l = Mid;
  if (k == 2) l = High;
  if (k == 3) l = static_cast<Level>(3);
  return level_weight(l);
}

int32_t count_kinds(int32_t n) {
  int32_t evens = 0;
  int32_t odds = 0;
  for (int32_t i = 0; i < n; i++) {
    switch (i % 4) {
      case 0:
      case 2:
        evens++;
        continue;             // continues the for loop
      case 3:
        if (i > 5) break;     // leaves the switch only
        odds += 100;
        break;
      default:
        odds++;
    }
    odds += 1000;
  }
  return evens * 1000000 + odds;
}

int32_t loop_in_switch(int32_t x) {
  int32_t r = 0;
  switch (x) {
    case 1:
      for (int32_t i = 0; i < 10; i++) {
        if (i == 3) break;    // leaves the loop, not the switch
        r += i;
      }
      r += 100;
    case 2:
      while (r < 1000) {
        r += 300;
        if (r > 500) continue;
        r += 1;
      }
      break;
  }
  return r;
}

int32_t nested(int32_t a, int32_t b) {
  int32_t r = 0;
  switch (a) {
    case 1:
      switch (b) {
        case 1: r = 11; break;
        case 2: r = 12;
        default: r += 100;
      }
      r += 1000;
      break;
    case 2:
      r = 2;
      break;
  }
  return r;
}

int32_t nested_continue(int32_t n) {
  int32_t r = 0;
  for (int32_t i = 0; i < n; i++) {
    switch (i % 3) {
      case 0:
        switch (i % 2) {
          case 0: continue;   // continues the for loop through both switches
          default: r += 1;
        }
        r += 10;
        break;
      default:
        r += 100;
    }
  }
  return r;
}

int32_t wide(int64_t x) {
  switch (x) {
    case 5000000000: return 1;
    case -5000000000: return 2;
    case 1: return 3;
    default: return 4;
  }
}

int32_t unsigned_cond(uint32_t x) {
  switch (x) {
    case 4294967295u: return 1;
    case 0: return 2;
    default: return 3;
  }
}

int32_t narrow_cond(int8_t x) {
  switch (x) {
    case -128: return 1;
    case 127: return 2;
    case 'a': return 3;
    default: return 4;
  }
}

int32_t bool_cond(bool b) {
  switch (b) {
    case true: return 1;
    case false: return 0;
  }
  return 5;
}

int32_t ub_in_case(int32_t x, int32_t y) {
  switch (x) {
    case 0: return y / x;     // division by zero: ub
    case 1: return y + 2147483647;
    default: return y;
  }
}

int32_t abort_in_case(int32_t x) {
  int32_t r = 1;
  switch (x) {
    case 0: r = 2; break;
    case 9: abort();
  }
  return r;
}

// A declaration after the last label is never jumped over.
int32_t decl_after_labels(int32_t x) {
  int32_t r = 0;
  switch (x) {
    case 1:
      r = 1;
      break;
    default:
      int32_t y = x * 2;
      r = y + 1;
  }
  return r;
}

int32_t empty_switch(int32_t x) {
  int32_t r = 3;
  switch (x) {}
  switch (x) { default: r += x; }
  return r;
}

// lhl-case: classify [0]
// lhl-case: classify [1]
// lhl-case: classify [2]
// lhl-case: classify [3]
// lhl-case: classify [4]
// lhl-case: classify [-5]
// lhl-case: classify [-2147483648]
// lhl-case: no_default [1]
// lhl-case: no_default [2]
// lhl-case: no_default [3]
// lhl-case: default_first [5]
// lhl-case: default_first [6]
// lhl-case: default_first [7]
// lhl-case: default_first [8]
// lhl-case: returns [0]
// lhl-case: returns [255]
// lhl-case: returns [17]
// lhl-case: calc_code [0,7,5]
// lhl-case: calc_code [1,7,5]
// lhl-case: calc_code [2,7,5]
// lhl-case: calc_code [3,7,5]
// lhl-case: calc_code [3,7,0]
// lhl-case: calc_code [4,7,5]
// lhl-case: calc_code [2,65536,65536]
// lhl-case: level_code [0]
// lhl-case: level_code [1]
// lhl-case: level_code [2]
// lhl-case: level_code [3]
// lhl-case: count_kinds [0]
// lhl-case: count_kinds [1]
// lhl-case: count_kinds [12]
// lhl-case: loop_in_switch [1]
// lhl-case: loop_in_switch [2]
// lhl-case: loop_in_switch [3]
// lhl-case: nested [1,1]
// lhl-case: nested [1,2]
// lhl-case: nested [1,3]
// lhl-case: nested [2,1]
// lhl-case: nested [3,3]
// lhl-case: nested_continue [10]
// lhl-case: wide [5000000000]
// lhl-case: wide [-5000000000]
// lhl-case: wide [1]
// lhl-case: wide [705032704]
// lhl-case: unsigned_cond [4294967295]
// lhl-case: unsigned_cond [0]
// lhl-case: unsigned_cond [1]
// lhl-case: narrow_cond [-128]
// lhl-case: narrow_cond [127]
// lhl-case: narrow_cond [97]
// lhl-case: narrow_cond [0]
// lhl-case: bool_cond [true]
// lhl-case: bool_cond [false]
// lhl-case: ub_in_case [0,5]
// lhl-case: ub_in_case [1,5]
// lhl-case: ub_in_case [1,-5]
// lhl-case: ub_in_case [2,5]
// lhl-case: abort_in_case [0]
// lhl-case: abort_in_case [9]
// lhl-case: abort_in_case [5]
// lhl-case: decl_after_labels [1]
// lhl-case: decl_after_labels [5]
// lhl-case: empty_switch [4]
