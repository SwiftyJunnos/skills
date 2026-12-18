// Local lvalue references to locals, parameters, struct fields, and
// constant-indexed array elements.
#include <cstdint>

struct Pair {
  int32_t a;
  int32_t b;
};

int32_t alias_local(int32_t x) {
  int32_t v = x;
  int32_t& r = v;
  const int32_t& cr = r;
  r += 10;
  v *= 2;
  return cr + r;
}

Pair alias_field(Pair p) {
  int32_t& ra = p.a;
  int32_t& rb = p.b;
  int32_t tmp = ra;
  ra = rb;
  rb = tmp;
  return p;
}

int32_t alias_elem(int32_t x) {
  int32_t arr[3] = {1, 2, 3};
  int32_t& mid = arr[1];
  mid = x;
  arr[1] += 5;
  return arr[0] + mid + arr[2];
}

int32_t alias_param(int32_t x) {
  int32_t& r = x;
  r++;
  return x;
}

// lhl-case: alias_local [5]
// lhl-case: alias_local [-3]
// lhl-case: alias_field [[10,20]]
// lhl-case: alias_elem [100]
// lhl-case: alias_param [41]
