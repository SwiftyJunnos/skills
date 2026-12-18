// expect-reject: null pointer argument
#include <stddef.h>
struct div32 { unsigned magic; unsigned char more; };
unsigned get(const struct div32 *d) { return d->magic; }
unsigned f(unsigned m) {
  return get(NULL) + m;
}
