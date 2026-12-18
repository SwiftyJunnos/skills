// A struct with a pointer field that no function reads or writes (a broken-
// down time's zone name, a list link): the struct is accepted, the field is
// a placeholder of the target's pointer size, and every use of it is a
// rejection (reject/ptr_field_*.c). Copies, initializers that omit the
// field, sizeof and nesting are fine. A function whose parameters or result
// hold such a struct is tested through a caller.
#include <stdint.h>
#include <stddef.h>

struct tmx {
  int32_t sec;
  int32_t min;
  int64_t gmtoff;
  const char *zone;
};

struct node { int32_t key; struct node *next; };

struct wrap { struct tmx t; int32_t tag; };

static const struct tmx epoch = {1, 2, 3};

static struct tmx bump(struct tmx t, int32_t d) {
  t.sec += d;
  return t;
}

int32_t secs(int32_t s, int32_t m) {
  struct tmx t = {s, m, 0};
  struct tmx u = bump(t, 1);
  return u.sec + t.min * 60;
}

int64_t sizes(void) {
  return (int64_t)sizeof(struct tmx) * 1000 + (int64_t)sizeof(struct node) * 10
         + (int64_t)(sizeof(struct wrap) - sizeof(struct tmx));
}

int64_t nested(int32_t a) {
  struct wrap w = {{a, 0}, 3};
  struct wrap v = w;
  v.t.gmtoff = epoch.gmtoff + a;
  return v.t.gmtoff + w.tag + epoch.sec + epoch.min;
}

int32_t keys(int32_t a) {
  struct node n[3] = {{a}, {a + 1}};
  return n[0].key + n[1].key + n[2].key;
}

// lhl-case: secs [5,2]
// lhl-case: secs [2147483647,0]
// lhl-case: secs [0,35791395]
// lhl-case: sizes []
// lhl-case: nested [4]
// lhl-case: nested [-2147483648]
// lhl-case: keys [7]
// lhl-case: keys [2147483647]

// Formerly a rejection program (a struct with an `int *` field, never
// used; rejected as a pointer type before unused pointer fields were in the
// slice), now translated.
struct s { int *p; };
int f(int a) { return a; }

// lhl-case: f [3]
