// expect-reject: #include <time.h>
// lhl-implementation
#include <time.h>
struct tm { int tm_sec; };
int f(struct tm t) { return t.tm_sec; }
