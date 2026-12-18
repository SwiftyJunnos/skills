// Fixed-size arrays: locals, struct fields, partial init, bounds checking.
#include <cstdint>

struct Buf {
  int32_t data[4];
  int32_t len;
};

int32_t sum_buf(Buf b) {
  int32_t s = 0;
  for (int32_t i = 0; i < b.len; i++) {
    s += b.data[i];
  }
  return s;
}

int32_t local_arr(int32_t idx) {
  int32_t a[4] = {10, 20};
  a[2] = 30;
  a[3] = a[0] + a[1];
  return a[idx];
}

Buf fill_buf(int32_t base) {
  Buf b{};
  b.len = 4;
  for (int32_t i = 0; i < 4; i++) {
    b.data[i] = base + i * 2;
  }
  return b;
}

// lhl-case: sum_buf [[[1,2,3,4],4]]
// lhl-case: sum_buf [[[5,6],4]]
// lhl-case: sum_buf [[[1,2,3,4],5]]
// lhl-case: local_arr [0]
// lhl-case: local_arr [3]
// lhl-case: local_arr [4]
// lhl-case: local_arr [-1]
// lhl-case: fill_buf [10]
