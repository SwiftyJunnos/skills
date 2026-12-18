// expect-reject: macro redefining true
#define true 0
int f(int a) {
  return a;
}
