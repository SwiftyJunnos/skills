// Structs and fixed arrays by value: initializers (omitted members are zero),
// copies on assignment, on passing and on return (a callee's writes do not
// reach the caller), nested fields and elements as places, arrays of structs,
// and indexing out of bounds (any element outside 0..N-1, also the slot just
// past the end and a trailing member array) is undefined.
#include <stdbool.h>

#define N 4

struct pt { int x; int y; };
struct poly { struct pt v[N]; int n; bool closed; };
struct grid { int cells[N]; struct pt corner; };

struct pt mkpt(int x, int y) {
  struct pt p = {x, y};
  return p;
}

int bump(struct pt p) {
  p.x += 100;
  return p.x;
}

int copies(int a) {
  struct pt p = {a, a + 1};
  struct pt q = p;
  q.x = 0;
  int b = bump(p);
  return p.x * 1000 + q.x * 100 + b - p.y;
}

struct poly square(int s) {
  struct poly g = {{{0, 0}, {s, 0}}, 2, false};
  g.v[2] = mkpt(s, s);
  g.v[3].x = 0;
  g.v[3].y = s;
  g.n = 4;
  g.closed = true;
  return g;
}

int perimeter(struct poly g) {
  int t = 0;
  for (int i = 0; i < g.n; i++) {
    int j = (i + 1) % g.n;
    int dx = g.v[j].x - g.v[i].x;
    int dy = g.v[j].y - g.v[i].y;
    t += (dx < 0 ? -dx : dx) + (dy < 0 ? -dy : dy);
  }
  return t;
}

int local_array(int i) {
  int a[N] = {10, 20};
  a[3] = 40;
  return a[i];
}

int write_at(int i) {
  int a[N] = {0};
  a[i] = 7;
  return a[0] + a[N - 1];
}

int trailing(struct grid g, int i) {
  return g.cells[i];
}

struct grid fill(int v) {
  struct grid g = {{0}, {0, 0}};
  for (int i = 0; i < N; i++) g.cells[i] = v * i;
  g.corner.x = v;
  return g;
}

int big(int i) {
  int a[4096] = {1};
  a[4095] = 2;
  return a[i];
}

struct poly passthrough(struct poly p) {
  return p;
}

bool closed_of(struct poly p) {
  struct poly q = passthrough(p);
  return q.closed;
}

// lhl-case: mkpt [3,-4]
// lhl-case: copies [5]
// lhl-case: copies [2147483647]
// lhl-case: square [3]
// lhl-case: perimeter [[[[0,0],[3,0],[3,4],[0,4]],4,true]]
// lhl-case: perimeter [[[[0,0],[2147483647,0]],2,false]]
// lhl-case: perimeter [[[[0,0]],5,false]]
// lhl-case: perimeter [[[],0,false]]
// lhl-case: local_array [0]
// lhl-case: local_array [2]
// lhl-case: local_array [3]
// lhl-case: local_array [4]
// lhl-case: local_array [-1]
// lhl-case: write_at [3]
// lhl-case: write_at [4]
// lhl-case: write_at [-2147483648]
// lhl-case: trailing [[[1,2,3,4],[5,6]],3]
// lhl-case: trailing [[[1,2,3,4],[5,6]],4]
// lhl-case: fill [5]
// lhl-case: big [0]
// lhl-case: big [4095]
// lhl-case: big [4096]
// lhl-case: passthrough [[[[1,2]],1,true]]
// lhl-case: closed_of [[[],0,true]]
