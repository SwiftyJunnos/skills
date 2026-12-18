// const and constexpr objects of static storage duration: namespace-scope
// scalars and lookup tables (const, constexpr, static const), block-scope
// static const / static constexpr tables, constexpr and const locals; their
// initializers folded as clang does (conversions wrap, C++20 << wraps,
// enumerators and other constants), used in expressions, array bounds and case
// labels.
#include <cstdint>

const int32_t kBase = 1000;
constexpr int32_t kShift = 3;
static const uint8_t kMask = 0x1F;
constexpr int32_t kDerived = kBase * 2 + (kShift << 4);   // 2048
constexpr uint32_t kWrapped = static_cast<uint32_t>(-1);   // 4294967295
constexpr int32_t kSignBit = 1 << 31;                      // C++20: wraps to INT_MIN
constexpr int8_t kNarrow = static_cast<int8_t>(200);       // -56
constexpr bool kFlag = kBase > 999 && !(kShift == 0);
constexpr int64_t kNeg = -9223372036854775807 - 1;
constexpr int32_t kLen = 5;
constexpr int32_t kPick = kLen > 4 ? 40 : 4;

enum class Tier : uint8_t { Bronze = 1, Silver, Gold };
constexpr Tier kDefaultTier = Tier::Silver;

static const int32_t kSquares[8] = {0, 1, 4, 9, 16, 25, 36, 49};
constexpr uint16_t kPartial[6] = {7, 8};                   // the rest zero
const int32_t kSized[kLen] = {kBase, kShift, kMask, -1, 'a'};

struct Rule {
  int32_t lo;
  int32_t hi;
  bool open;
};
constexpr Rule kRules[3] = {{0, 9, false}, {10, 99, true}, {100, 999, false}};
const Rule kOne = {-5, 5, true};
constexpr Rule kZero = {};

namespace cfg {
constexpr int32_t kLimit = 64;
const int16_t kSteps[4] = {1, -2, 3, -4};
}

int32_t base_plus(int32_t x) { return x + kBase; }

int64_t scalars() {
  return kDerived + kMask + kNarrow + static_cast<int64_t>(kWrapped) + kFlag + kPick;
}

int32_t sign_bit() { return kSignBit; }

int64_t neg_min() { return kNeg; }

int32_t square(int32_t i) { return kSquares[i]; }

int32_t partial(int32_t i) { return kPartial[i]; }

int32_t sized(int32_t i) {
  int32_t local[kLen] = {};
  local[kLen - 1] = kSized[i];
  return local[4] + kLen;
}

int32_t rule_for(int32_t v) {
  for (int32_t i = 0; i < 3; i++) {
    if (v >= kRules[i].lo && v <= kRules[i].hi) return kRules[i].open ? i + 10 : i;
  }
  return -1;
}

Rule one(bool zero) { return zero ? kZero : kOne; }

int32_t tier_value() { return static_cast<int32_t>(kDefaultTier); }

int32_t limits(int32_t i) { return cfg::kLimit + cfg::kSteps[i]; }

int32_t case_on_const(int32_t x) {
  switch (x) {
    case kShift: return 1;
    case kLen: return 2;
    case kBase + 1: return 3;
    default: return 0;
  }
}

// Block-scope static const tables: initialized once, before any call.
int32_t days_in(int32_t month) {
  static const uint8_t kDays[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
  return kDays[month - 1];
}

int32_t shadowed(int32_t i) {
  static constexpr int32_t kTable[3] = {1, 2, 3};
  int32_t s = kTable[i];
  {
    static const int32_t kTable[3] = {10, 20, 30};   // another object, same name
    s += kTable[i];
  }
  return s;
}

int32_t same_name_elsewhere(int32_t i) {
  static const int32_t kTable[3] = {100, 200, 300};
  return kTable[i];
}

int32_t locals(int32_t x) {
  constexpr int32_t k = kShift * 7;
  const int32_t c = x * 2;                 // a const local, not a constant
  constexpr int16_t ks[3] = {5, 6, 7};
  return k + c + ks[2];
}

// lhl-case: base_plus [1]
// lhl-case: base_plus [2147483647]
// lhl-case: scalars []
// lhl-case: sign_bit []
// lhl-case: neg_min []
// lhl-case: square [0]
// lhl-case: square [7]
// lhl-case: square [8]
// lhl-case: square [-1]
// lhl-case: partial [1]
// lhl-case: partial [5]
// lhl-case: partial [6]
// lhl-case: sized [0]
// lhl-case: sized [2]
// lhl-case: sized [4]
// lhl-case: sized [5]
// lhl-case: rule_for [5]
// lhl-case: rule_for [50]
// lhl-case: rule_for [500]
// lhl-case: rule_for [5000]
// lhl-case: rule_for [-1]
// lhl-case: one [true]
// lhl-case: one [false]
// lhl-case: tier_value []
// lhl-case: limits [1]
// lhl-case: limits [3]
// lhl-case: limits [4]
// lhl-case: case_on_const [3]
// lhl-case: case_on_const [5]
// lhl-case: case_on_const [1001]
// lhl-case: case_on_const [1000]
// lhl-case: days_in [1]
// lhl-case: days_in [2]
// lhl-case: days_in [12]
// lhl-case: days_in [13]
// lhl-case: days_in [0]
// lhl-case: shadowed [0]
// lhl-case: shadowed [2]
// lhl-case: same_name_elsewhere [1]
// lhl-case: locals [4]
// lhl-case: locals [-1073741824]
// lhl-case: locals [1073741824]
