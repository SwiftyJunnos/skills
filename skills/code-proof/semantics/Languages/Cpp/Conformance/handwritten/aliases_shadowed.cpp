// A namespace-scope alias shadowing one of an enclosing namespace
// ([basic.lookup.unqual]): inside `wide`, `V` is the inner alias, in the types
// clang keeps unexpanded (a local array's element, a range-based for variable,
// a block-scope constant table, an array-typed initializer list) as much as in
// a parameter's. The outer `V` is `signed char`, so reading the wrong one
// truncates.
#include <cstdint>

using V = signed char;

namespace wide {
using V = int64_t;
using Row = V[3];

int64_t local_array(int64_t x) {
  V arr[2] = {};
  arr[1] = x;
  arr[0] = arr[1] * 2;
  return arr[0] + arr[1];
}

int64_t range_sum(int64_t x) {
  V xs[3] = {x, 300, -x};
  int64_t s = 0;
  for (V v : xs) s = s * 1000 + v;
  for (const V& v : xs) s += v;
  for (V& v : xs) v += 1000;
  return s + xs[0] + xs[2];
}

int64_t table(int64_t i) {
  static const V t[3] = {1000, 2000000000000, -5};
  return t[i];
}

int64_t row_sum(int64_t x) {
  Row r = {x, x + 1, x + 2};
  V s = 0;
  for (V v : r) s += v;
  return s;
}

namespace deeper {
int64_t inherited(int64_t x) {
  V arr[2] = {x, 1};
  for (V& v : arr) v *= 3;
  return arr[0] - arr[1];
}
}
}

signed char narrow(signed char c) {
  V arr[2] = {c, 1};
  for (V& v : arr) v = static_cast<V>(v + 1);
  return arr[0];
}

int64_t local_array(int64_t x) { return wide::local_array(x); }
int64_t range_sum(int64_t x) { return wide::range_sum(x); }
int64_t table(int64_t i) { return wide::table(i); }
int64_t row_sum(int64_t x) { return wide::row_sum(x); }
int64_t inherited(int64_t x) { return wide::deeper::inherited(x); }

// lhl-case: local_array [1000]
// lhl-case: local_array [-4611686018427387904]
// lhl-case: local_array [4611686018427387904]
// lhl-case: range_sum [500]
// lhl-case: range_sum [-200]
// lhl-case: table [1]
// lhl-case: table [2]
// lhl-case: table [3]
// lhl-case: row_sum [1000]
// lhl-case: row_sum [9223372036854775806]
// lhl-case: inherited [400]
// lhl-case: inherited [3074457345618258603]
// lhl-case: narrow [5]
// lhl-case: narrow [127]
