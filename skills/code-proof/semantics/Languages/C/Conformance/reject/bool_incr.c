// expect-reject: ++ on a non-int
#include <stdbool.h>
bool f(bool b) {
  b++;
  return b;
}
