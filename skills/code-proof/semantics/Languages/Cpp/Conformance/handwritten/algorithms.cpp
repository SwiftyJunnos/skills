// Small C++20 algorithms combining namespaces, aggregate structs, fixed arrays,
// lvalue references, and overloads.
#include <cstdint>

namespace algo {
struct Arr5 {
  int32_t v[5];
};

void swap(int32_t& a, int32_t& b) {
  int32_t t = a;
  a = b;
  b = t;
}

void sort(Arr5& a) {
  for (int32_t i = 1; i < 5; i++) {
    int32_t j = i;
    while (j > 0 && a.v[j - 1] > a.v[j]) {
      int32_t cur = a.v[j];
      swap(a.v[j - 1], cur);
      a.v[j] = cur;
      j--;
    }
  }
}

int32_t bsearch(const Arr5& a, int32_t target) {
  int32_t lo = 0;
  int32_t hi = 4;
  while (lo <= hi) {
    int32_t mid = lo + (hi - lo) / 2;
    if (a.v[mid] == target) return mid;
    if (a.v[mid] < target) lo = mid + 1;
    else hi = mid - 1;
  }
  return -1;
}
}

algo::Arr5 sort5(algo::Arr5 a) {
  algo::sort(a);
  return a;
}

int32_t find_sorted(algo::Arr5 a, int32_t target) {
  algo::sort(a);
  return algo::bsearch(a, target);
}

// lhl-case: sort5 [[[5,1,4,2,3]]]
// lhl-case: sort5 [[[9,-2,0,9,-10]]]
// lhl-case: find_sorted [[[5,1,4,2,3]],4]
// lhl-case: find_sorted [[[5,1,4,2,3]],7]
