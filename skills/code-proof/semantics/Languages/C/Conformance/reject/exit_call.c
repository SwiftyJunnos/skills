// expect-reject: library function exit
#include <stdlib.h>
int f(int a) {
  if (a) exit(1);
  return a;
}
