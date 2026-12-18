// Named and nested namespaces with structs and functions.
#include <cstdint>

namespace math {
struct Vec2 {
  int32_t x;
  int32_t y;
};

int32_t dot(Vec2 a, Vec2 b) {
  return a.x * b.x + a.y * b.y;
}

namespace detail {
int32_t scale(int32_t v, int32_t k) {
  return v * k;
}
}
}

namespace other::inner {
int32_t scale(int32_t v, int32_t k) {
  return v + k;
}
}

int32_t run_ns(int32_t x, int32_t y, int32_t k) {
  math::Vec2 a{x, y};
  int32_t bx = math::detail::scale(x, k);
  int32_t by = other::inner::scale(y, k);
  math::Vec2 b{bx, by};
  return math::dot(a, b);
}

// lhl-case: run_ns [2,3,4]
// lhl-case: run_ns [-1,5,2]
