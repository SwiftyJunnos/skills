// Multidimensional mutable file-scope arrays (added for libfixmath's fix16_atan2 cache,
// `static fix16_t _fix16_atan_cache_index[2][4096]`): a two-row key table and a value table written
// by nested index in one function and read in another, a 3-dimensional counter, an index out of
// range in either dimension (ub), and the static initializers of a fresh process.
#include <stdint.h>

static int32_t keys[2][8] = { { 0 }, { 0 } };
static int32_t vals[8];
static uint8_t cube[2][3][4] = { { { 1, 2 }, { 3 } }, { { 4 } } };
int32_t grid[3][2] = { { 1, 2 }, { 3, 4 }, { 5, 6 } };

static int32_t slow(int32_t x, int32_t y) { return x * 3 - y; }

static int32_t cached(int32_t x, int32_t y) {
  uint32_t h = ((uint32_t)x ^ (uint32_t)y) & 7u;
  if (keys[0][h] == x && keys[1][h] == y)
    return vals[h] + 1000;
  int32_t v = slow(x, y);
  keys[0][h] = x;
  keys[1][h] = y;
  vals[h] = v;
  return v;
}

int32_t twice(int32_t x, int32_t y) {
  int32_t a = cached(x, y);
  int32_t b = cached(x, y);
  return a * 10000 + b;
}

int32_t collide(int32_t x, int32_t y, int32_t z) {
  int32_t a = cached(x, y);
  int32_t b = cached(z, y);
  int32_t c = cached(x, y);
  return a + b * 100 + c * 10000;
}

int32_t cube_bump(int i, int j, int k) {
  cube[i][j][k] += 7;
  cube[1][2][3]++;
  return cube[i][j][k] * 100 + cube[1][2][3] + cube[0][0][1];
}

int32_t grid_rows(int r, int c) {
  grid[r][c] = grid[r][c] * 2 + grid[2 - r][1 - c];
  return grid[0][0] + grid[1][1] * 10 + grid[2][0] * 100 + grid[r][c] * 1000;
}

int32_t initial(void) {
  return keys[0][3] + keys[1][7] + vals[5] + cube[0][1][0] * 10 + cube[1][0][0] * 100 + grid[2][1];
}

// lhl-case: twice [3,4]
// lhl-case: twice [-5,9]
// lhl-case: twice [0,0]
// lhl-case: collide [1,2,9]
// lhl-case: collide [1,2,1]
// lhl-case: collide [5,5,13]
// lhl-case: cube_bump [0,0,0]
// lhl-case: cube_bump [1,2,3]
// lhl-case: cube_bump [0,1,3]
// lhl-case: cube_bump [2,0,0]
// lhl-case: cube_bump [0,3,0]
// lhl-case: cube_bump [0,0,4]
// lhl-case: cube_bump [-1,0,0]
// lhl-case: grid_rows [0,0]
// lhl-case: grid_rows [2,1]
// lhl-case: grid_rows [1,0]
// lhl-case: grid_rows [3,0]
// lhl-case: grid_rows [0,2]
// lhl-case: initial []
