// A read-only byte buffer with a length (README, "Pointer walks"): a
// UTF-8 decoder in the style of a C library's iterator, `iterate(const
// uint8_t *str, long len, int32_t *dst)`, reading str[0..3] guarded by
// length checks, its result through an out-parameter. A negative length is
// an error here; a NUL-terminated scan (`nul_len`) is plain indexing, so a
// buffer without the terminator is read past its end: `ub`. The buffer is a whole local
// array, or a scalar byte; a length larger than the buffer makes a read
// past it `ub` exactly where the sanitized build reports it.
#include <stdint.h>
static int32_t cont(uint8_t b) { return (b & 0xC0) == 0x80; }
// Decodes one code point from str[0..len-1] into *dst; returns the bytes
// consumed, or a negative error.
static long iterate(const uint8_t *str, long len, int32_t *dst) {
  *dst = -1;
  if (len < 0) return -1;
  if (len == 0) return 0;
  int32_t uc = str[0];
  if (uc < 0x80) { *dst = uc; return 1; }
  if (uc < 0xC2) return -3;
  if (uc < 0xE0) {
    if (len < 2 || !cont(str[1])) return -3;
    *dst = ((uc & 0x1F) << 6) | (str[1] & 0x3F);
    return 2;
  }
  if (uc < 0xF0) {
    if (len < 3 || !cont(str[1]) || !cont(str[2])) return -3;
    int32_t r = ((uc & 0x0F) << 12) | ((str[1] & 0x3F) << 6) | (str[2] & 0x3F);
    if (r < 0x800 || (r >= 0xD800 && r < 0xE000)) return -3;
    *dst = r;
    return 3;
  }
  if (uc < 0xF5) {
    if (len < 4 || !cont(str[1]) || !cont(str[2]) || !cont(str[3])) return -3;
    int32_t r = ((uc & 0x07) << 18) | ((str[1] & 0x3F) << 12) | ((str[2] & 0x3F) << 6) | (str[3] & 0x3F);
    if (r < 0x10000 || r > 0x10FFFF) return -3;
    *dst = r;
    return 4;
  }
  return -3;
}
// Four bytes of a local array, `len` of them claimed.
int64_t dec(int32_t b0, int32_t b1, int32_t b2, int32_t b3, long len) {
  uint8_t s[4] = {(uint8_t)b0, (uint8_t)b1, (uint8_t)b2, (uint8_t)b3};
  int32_t cp = 0;
  long n = iterate(s, len, &cp);
  return n * 10000000 + cp;
}

// A single byte passed as &b, with a claimed length.
int64_t dec1(int32_t b0, long len) {
  uint8_t b = (uint8_t)b0;
  int32_t cp = 0;
  long n = iterate(&b, len, &cp);
  return n * 10000000 + cp;
}

// Two code points from one buffer, the second at the offset the first
// returned.
int64_t dec2(int32_t b0, int32_t b1, int32_t b2, int32_t b3) {
  uint8_t s[4] = {(uint8_t)b0, (uint8_t)b1, (uint8_t)b2, (uint8_t)b3};
  int32_t a = 0, c = 0;
  long n = iterate(s, 4, &a);
  if (n <= 0) return n;
  long m = iterate(&s[n], 4 - n, &c);
  return m * 100000000 + a * 1000 + c;
}

// The length of a NUL-terminated byte string.
static long nul_len(const uint8_t *s) {
  long n = 0;
  while (s[n] != 0) n++;
  return n;
}

long scan(int32_t b0, int32_t b1, int32_t b2) {
  uint8_t s[3] = {(uint8_t)b0, (uint8_t)b1, (uint8_t)b2};
  return nul_len(s);
}

// lhl-case: dec [65, 0, 0, 0, 1]
// lhl-case: dec [65, 0, 0, 0, 0]
// lhl-case: dec [65, 0, 0, 0, -1]
// lhl-case: dec [195, 169, 0, 0, 2]
// lhl-case: dec [195, 169, 0, 0, 1]
// lhl-case: dec [195, 65, 0, 0, 2]
// lhl-case: dec [192, 128, 0, 0, 2]
// lhl-case: dec [226, 130, 172, 0, 3]
// lhl-case: dec [237, 160, 128, 0, 3]
// lhl-case: dec [224, 128, 128, 0, 3]
// lhl-case: dec [240, 159, 152, 128, 4]
// lhl-case: dec [240, 159, 152, 128, 3]
// lhl-case: dec [244, 144, 128, 128, 4]
// lhl-case: dec [245, 128, 128, 128, 4]
// lhl-case: dec [240, 159, 152, 128, 5]
// lhl-case: dec [255, 0, 0, 0, 9]
// lhl-case: dec1 [65, 1]
// lhl-case: dec1 [195, 1]
// lhl-case: dec1 [195, 2]
// lhl-case: dec1 [226, 3]
// lhl-case: dec2 [195, 169, 65, 0]
// lhl-case: dec2 [65, 226, 130, 172]
// lhl-case: dec2 [65, 66, 0, 0]
// lhl-case: dec2 [128, 0, 0, 0]
// lhl-case: scan [65, 66, 0]
// lhl-case: scan [0, 66, 0]
// lhl-case: scan [65, 66, 67]
