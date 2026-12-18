// Aggregate structs: brace initialization, value initialization, copy, assign,
// nested structs, member access.
#include <cstdint>

struct Point {
  int32_t x;
  int32_t y;
};

struct Rect {
  Point lo;
  Point hi;
  bool active;
};

Point make_point(int32_t x, int32_t y) {
  Point p{x, y};
  Point q = p;
  q.x += 1;
  p = q;
  return p;
}

Rect default_rect() {
  Rect r{};
  return r;
}

int32_t area(Rect r) {
  if (!r.active) return 0;
  return (r.hi.x - r.lo.x) * (r.hi.y - r.lo.y);
}

// lhl-case: make_point [3,4]
// lhl-case: make_point [-10,20]
// lhl-case: default_rect []
// lhl-case: area [[[1,2],[5,7],true]]
// lhl-case: area [[[1,2],[5,7],false]]
