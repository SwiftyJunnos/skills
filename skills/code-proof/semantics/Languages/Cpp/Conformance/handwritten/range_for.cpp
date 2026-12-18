// Range-based for over fixed-size arrays ([stmt.ranged]): by value, by const
// reference and by reference; local arrays, struct fields, reference
// parameters, constant tables; break, continue, nesting, writes to the array
// during the loop, undefined behaviour in the body.
#include <cstdint>

struct Bag {
  int32_t n;
  int16_t items[4];
};

constexpr uint8_t kTable[5] = {3, 1, 4, 1, 5};
constexpr Bag kBag = {2, {10, 20, 30, 40}};

int32_t sum_values(int32_t a, int32_t b) {
  int32_t xs[4] = {a, b, a, b};
  int32_t s = 0;
  for (int32_t x : xs) s += x;
  return s;
}

int32_t sum_cref(int32_t a) {
  int64_t xs[3] = {a, 2 * static_cast<int64_t>(a), 7};
  int64_t s = 0;
  for (const int64_t& x : xs) s += x;
  return static_cast<int32_t>(s % 1000000);
}

// By value: each element is read when its iteration starts, so a write to a
// later element in an earlier iteration is seen (not a copy of the array taken
// before the loop), and the loop variable is a copy (a write to it after the
// read leaves the array as it was).
int32_t by_value_sees_writes() {
  int32_t xs[3] = {1, 2, 3};
  int32_t s = 0;
  for (int32_t x : xs) {
    xs[2] = 100;
    s = s * 1000 + x;
    x = 50;
  }
  return s + xs[0] + xs[1] + xs[2];
}

// By const reference: an alias, so it sees a write to its own element made
// during its iteration, after the iteration started (not a copy of the element
// taken at the start).
int32_t cref_aliases() {
  int32_t xs[3] = {1, 2, 3};
  int32_t s = 0;
  int32_t i = 0;
  for (const int32_t& x : xs) {
    int32_t before = x;
    xs[i] = before * 10;
    s = s * 1000 + x + before;
    i++;
  }
  return s;
}

int32_t double_in_place(int32_t k) {
  int32_t xs[4] = {k, 1, 2, 3};
  for (int32_t& x : xs) x *= 2;
  return xs[0] * 1000 + xs[1] * 100 + xs[2] * 10 + xs[3];
}

int32_t field_range(Bag b) {
  int32_t s = 0;
  for (int16_t v : b.items) s += v;
  for (int16_t& v : b.items) v = static_cast<int16_t>(v + 1);
  return s * 10 + b.items[3];
}

int32_t cref_param(const Bag& b) {
  int32_t best = -100000;
  for (const int16_t& v : b.items) {
    if (v > best) best = v;
  }
  return best;
}

void bump_all(Bag& b) {
  for (int16_t& v : b.items) v = static_cast<int16_t>(v * 2);
}

int32_t through_ref_param(int16_t a) {
  Bag b{1, {a, 2, 3, 4}};
  bump_all(b);
  return b.items[0] + b.items[3];
}

int32_t table_sum() {
  int32_t s = 0;
  for (uint8_t v : kTable) s += v;
  for (const uint8_t& v : kTable) s += v * 100;
  for (int16_t v : kBag.items) s += v * 10000;
  return s;
}

int32_t break_continue(int32_t stop) {
  int32_t xs[6] = {1, -2, 3, -4, 5, -6};
  int32_t s = 0;
  for (int32_t x : xs) {
    if (x < 0) continue;
    if (x == stop) break;
    s += x;
  }
  return s;
}

int32_t nested(int32_t k) {
  int32_t xs[3] = {1, 2, 3};
  int32_t ys[2] = {10, k};
  int32_t s = 0;
  for (int32_t x : xs)
    for (const int32_t& y : ys) s += x * y;
  return s;
}

int32_t structs_range() {
  Bag bags[2] = {{1, {1, 1, 1, 1}}, {2, {2, 2, 2, 2}}};
  int32_t s = 0;
  for (const Bag& b : bags) s += b.n * b.items[0];
  for (Bag b : bags) {
    b.n = 100;
    s += b.n;
  }
  return s + bags[0].n;
}

bool all_true(bool a, bool b) {
  bool bs[3] = {a, b, true};
  for (bool v : bs) {
    if (!v) return false;
  }
  return true;
}

int32_t overflow_in_body(int32_t k) {
  int32_t xs[2] = {k, k};
  int32_t s = 0;
  for (int32_t x : xs) s += x;
  return s;
}

// lhl-case: sum_values [1,2]
// lhl-case: sum_values [-5,1000]
// lhl-case: sum_cref [3]
// lhl-case: sum_cref [-2147483648]
// lhl-case: by_value_sees_writes []
// lhl-case: cref_aliases []
// lhl-case: double_in_place [4]
// lhl-case: double_in_place [1073741824]
// lhl-case: field_range [[0,[1,2,3,4]]]
// lhl-case: field_range [[0,[32767,1,1,32767]]]
// lhl-case: cref_param [[0,[-5,9,2,9]]]
// lhl-case: cref_param [[0,[-32768]]]
// lhl-case: through_ref_param [7]
// lhl-case: through_ref_param [20000]
// lhl-case: table_sum []
// lhl-case: break_continue [5]
// lhl-case: break_continue [3]
// lhl-case: break_continue [100]
// lhl-case: nested [0]
// lhl-case: nested [-7]
// lhl-case: structs_range []
// lhl-case: all_true [true,true]
// lhl-case: all_true [true,false]
// lhl-case: overflow_in_body [1000]
// lhl-case: overflow_in_body [1073741824]
