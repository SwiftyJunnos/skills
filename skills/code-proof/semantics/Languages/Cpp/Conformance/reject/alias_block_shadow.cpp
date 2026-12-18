// expect-reject: block-scope type alias V shadowing a namespace-scope type
// clang keeps an alias's name in an array type (`V[2]`), which the frontend
// reads at namespace scope, so a block-scope alias may not shadow a
// namespace-scope alias, struct or enum.
#include <cstdint>
using V = signed char;
int64_t f(int64_t x) {
  using V = int64_t;
  V arr[2] = {};
  arr[1] = x;
  return arr[1];
}
