// Direct array element writes: in-bounds and out-of-bounds (UB).
#include <cstdint>

int32_t write_elem(int32_t idx, int32_t val) {
  int32_t a[4] = {1, 2, 3, 4};
  a[idx] = val;
  return a[0] + a[1] + a[2] + a[3];
}

// lhl-case: write_elem [0,10]
// lhl-case: write_elem [3,20]
// lhl-case: write_elem [4,99]
// lhl-case: write_elem [-1,99]
