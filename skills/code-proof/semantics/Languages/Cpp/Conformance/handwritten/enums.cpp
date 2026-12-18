// enum and enum class ([dcl.enum]): scoped and unscoped, fixed underlying types,
// implicit values, the conversions C++20 defines (unscoped promotes to int,
// scoped only by static_cast; into an enum with a fixed underlying type an
// integral conversion modulo 2^N; into one without, constants inside its values),
// enums as parameters, results, fields, array elements and overload keys.
#include <cstdint>

enum Color { Red, Green = 5, Blue };          // values 0, 5, 6: range 0..7
enum Sign { Neg = -3, Zero, Pos = 3 };        // range -4..3
enum class Dir : uint8_t { N = 1, E, S = 200, W };
enum class Big : int64_t { Lo = -9000000000, Hi = 9000000000 };
enum class Plain { A, B, C };                 // fixed underlying type int
enum Small : int8_t { Tiny = -128, Huge = 127 };
enum { Width = 4, Height = Width * 3 };       // anonymous: integer constants

namespace geo {
enum class Axis : uint16_t { X = 10, Y = 20 };
enum Corner { NW, NE, SE, SW };
}

struct Pixel {
  Color c;
  Dir d;
};

int32_t color_value(int32_t which) {
  Color c = Red;
  if (which == 1) c = Green;
  if (which == 2) c = Blue;
  return c;                                   // unscoped: implicit promotion
}

int32_t color_arith(int32_t k) {
  return Blue * k + Green - Red;              // operands promoted to int
}

bool color_cmp(int32_t which) {
  Color c = which == 0 ? Red : Blue;
  return c < Green;
}

int32_t sign_value(int32_t k) {
  Sign s = Zero;                              // -2
  if (k > 0) s = Pos;
  if (k < 0) s = Neg;
  return s + 100;
}

// Into an enum with a fixed underlying type: an integral conversion (wraps).
int32_t dir_from_int(int32_t v) {
  Dir d = static_cast<Dir>(v);
  return static_cast<int32_t>(d);
}

uint8_t dir_next(Dir d) {
  return static_cast<uint8_t>(static_cast<uint8_t>(d) + 1);
}

Dir dir_pick(bool south) {
  return south ? Dir::S : Dir::W;             // W is 201
}

bool dir_is(Dir d, Dir e) {
  return d == e;                              // scoped: compared without promotion
}

int64_t big_span() {
  return static_cast<int64_t>(Big::Hi) - static_cast<int64_t>(Big::Lo);
}

Big big_from(int64_t v) {
  return static_cast<Big>(v);
}

int32_t plain_order(int32_t v) {
  Plain p = static_cast<Plain>(v);
  if (p == Plain::C) return 30;
  if (p > Plain::A) return 20;
  return static_cast<int32_t>(p);
}

int32_t small_mix(int32_t v) {
  Small s = static_cast<Small>(v);            // wraps into int8_t
  return s;
}

// Into an enum without a fixed underlying type: constants inside its values;
// 7 is outside every enumerator but inside 0..7, -4 the bottom of -4..3; a
// constant converted first keeps its converted value.
int32_t color_cast_const() {
  Color a = static_cast<Color>(7);
  Color b = (Color)3;
  Sign c = static_cast<Sign>(-4);
  Color d = static_cast<Color>(static_cast<int8_t>(261));   // 261 wraps to 5
  return a * 1000 + b * 100 + d * 10 + c;
}

int32_t anon_constants() {
  int32_t area = Width * Height;
  return area;
}

uint32_t axis_sum() {
  geo::Axis a = geo::Axis::X;
  geo::Corner c = geo::SE;
  return static_cast<uint32_t>(a) + static_cast<uint32_t>(geo::Axis::Y) + c;
}

Pixel make_pixel(int32_t which) {
  Pixel p{Red, Dir::N};
  if (which > 0) {
    p.c = Blue;
    p.d = Dir::E;
  }
  return p;
}

int32_t pixel_code(int32_t which) {
  Pixel p = make_pixel(which);
  return p.c * 1000 + static_cast<int32_t>(p.d);
}

int32_t enum_array(int32_t i) {
  Dir ds[4] = {Dir::N, Dir::E, Dir::S, Dir::W};
  return static_cast<int32_t>(ds[i]);
}

// Overloads told apart by an enum type.
int32_t weigh(Color c) { return 1000 + c; }
int32_t weigh(int32_t v) { return 2000 + v; }
int32_t weigh(Dir d) { return 3000 + static_cast<int32_t>(d); }
int32_t weigh(Plain p) { return 4000 + static_cast<int32_t>(p); }   // underlying int, like weigh(int32_t)

int32_t overloads(int32_t v) {
  int32_t a = weigh(Blue);
  int32_t b = weigh(v);
  int32_t c = weigh(Dir::S);
  int32_t d = weigh(Plain::C);
  return a + b + c + d;
}

bool enum_to_bool(int32_t which) {
  Color c = which ? Green : Red;
  bool b = c;                                 // unscoped: IntegralToBoolean
  bool d = static_cast<bool>(static_cast<Plain>(which));
  return b && d;
}

int64_t widen(Color c, Sign s) {
  int64_t a = c;
  uint64_t b = static_cast<uint64_t>(s);      // -2 as uint64_t wraps
  return a + static_cast<int64_t>(b % 1000);
}

int32_t overflow_via_enum(int32_t k) {
  return Huge * k * 100000;                   // int overflow for large k: ub
}

// lhl-case: color_value [0]
// lhl-case: color_value [1]
// lhl-case: color_value [2]
// lhl-case: color_arith [3]
// lhl-case: color_arith [-7]
// lhl-case: color_cmp [0]
// lhl-case: color_cmp [1]
// lhl-case: sign_value [0]
// lhl-case: sign_value [1]
// lhl-case: sign_value [-1]
// lhl-case: dir_from_int [3]
// lhl-case: dir_from_int [300]
// lhl-case: dir_from_int [-1]
// lhl-case: dir_next [1]
// lhl-case: dir_next [255]
// lhl-case: dir_next [201]
// lhl-case: dir_pick [true]
// lhl-case: dir_pick [false]
// lhl-case: dir_is [1,1]
// lhl-case: dir_is [1,2]
// lhl-case: dir_is [200,201]
// lhl-case: big_span []
// lhl-case: big_from [-9223372036854775808]
// lhl-case: big_from [42]
// lhl-case: plain_order [0]
// lhl-case: plain_order [1]
// lhl-case: plain_order [2]
// lhl-case: plain_order [-5]
// lhl-case: plain_order [77]
// lhl-case: small_mix [127]
// lhl-case: small_mix [128]
// lhl-case: small_mix [-129]
// lhl-case: color_cast_const []
// lhl-case: anon_constants []
// lhl-case: axis_sum []
// lhl-case: make_pixel [0]
// lhl-case: make_pixel [1]
// lhl-case: pixel_code [0]
// lhl-case: pixel_code [5]
// lhl-case: enum_array [0]
// lhl-case: enum_array [3]
// lhl-case: enum_array [4]
// lhl-case: enum_array [-1]
// lhl-case: overloads [7]
// lhl-case: enum_to_bool [0]
// lhl-case: enum_to_bool [1]
// lhl-case: enum_to_bool [2]
// lhl-case: widen [6,-2]
// lhl-case: widen [0,3]
// lhl-case: widen [7,-4]
// lhl-case: overflow_via_enum [1000]
// lhl-case: overflow_via_enum [-1000]
// lhl-case: overflow_via_enum [0]
