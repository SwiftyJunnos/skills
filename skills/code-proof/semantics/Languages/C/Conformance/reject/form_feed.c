// expect-reject: control character
int f(void) { return 7; }
#define f g
int g(void) { return 9; }
