// typedef and using type aliases ([dcl.typedef]) of integer types, bool, enums,
// structs and arrays, at namespace and block scope, in parameter, result,
// field and local types; aliases of aliases.
#include <cstdint>

typedef int32_t i32;
using u8 = uint8_t;
typedef unsigned long long ull;
using Flag = bool;
using Word = u8;                       // an alias of an alias

struct Pair {
  i32 a;
  Word b;
};
typedef Pair PairT;
using Quad = int16_t[4];
using Pairs = PairT[2];

enum class Mode : u8 { Off, On };
using ModeT = Mode;

namespace net {
using Port = uint16_t;
typedef int64_t Stamp;
Port next_port(Port p) { return static_cast<Port>(p + 1); }
Stamp later(Stamp s, Port d) { return s + d; }
}

i32 add(i32 x, i32 y) { return x + y; }

Word to_word(i32 x) { return static_cast<Word>(x); }

ull big(ull x) { return x * 3; }

Flag positive(i32 x) { return x > 0; }

PairT make_pair(i32 a, Word b) {
  PairT p{a, b};
  return p;
}

i32 quad_sum(i32 k) {
  Quad q = {1, 2, 3, static_cast<int16_t>(k)};
  i32 s = 0;
  for (i32 i = 0; i < 4; i++) s += q[i];
  return s;
}

i32 pairs_total(i32 k) {
  Pairs ps = {{k, 1}, {2, 3}};
  return ps[0].a + ps[0].b + ps[1].a + ps[1].b;
}

ModeT flip(ModeT m) {
  return m == Mode::On ? Mode::Off : Mode::On;
}

i32 block_scope(i32 x) {
  typedef int8_t Narrow;
  using Wide = int64_t;
  Narrow n = static_cast<Narrow>(x);
  Wide w = static_cast<Wide>(x) * 1000000;
  return n + static_cast<i32>(w / 1000000);
}

uint16_t ports(uint16_t p) { return net::next_port(p); }

int64_t stamps(int64_t s, uint16_t d) { return net::later(s, d); }

// lhl-case: add [2,3]
// lhl-case: add [2147483647,1]
// lhl-case: to_word [300]
// lhl-case: to_word [-1]
// lhl-case: big [6148914691236517206]
// lhl-case: big [5]
// lhl-case: positive [1]
// lhl-case: positive [-1]
// lhl-case: make_pair [-7,255]
// lhl-case: quad_sum [10]
// lhl-case: quad_sum [-32768]
// lhl-case: pairs_total [5]
// lhl-case: flip [0]
// lhl-case: flip [1]
// lhl-case: block_scope [127]
// lhl-case: block_scope [128]
// lhl-case: block_scope [-2147483648]
// lhl-case: ports [65535]
// lhl-case: ports [80]
// lhl-case: stamps [9223372036854775807,1]
// lhl-case: stamps [-5,65535]
