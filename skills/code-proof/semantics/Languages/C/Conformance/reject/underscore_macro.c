// expect-reject: reserved name _lim
#define _lim 3
int f(int a) {
  return a + _lim;
}
