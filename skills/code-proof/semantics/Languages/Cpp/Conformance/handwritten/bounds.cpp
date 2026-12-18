// Boundary tests: max array length 4096, out-of-bounds at 4096, nested calls.
#include <cstdint>

int32_t big_array(int32_t idx) {
  int32_t a[4096]{};
  a[0] = 11;
  a[4095] = 42;
  return a[idx];
}

int32_t step1(int32_t x) { return x + 1; }
int32_t step2(int32_t x) { return step1(x) * 2; }
int32_t step3(int32_t x) { return step2(x) - 3; }

// lhl-case: big_array [0]
// lhl-case: big_array [4095]
// lhl-case: big_array [4096]
// lhl-case: step3 [10]
