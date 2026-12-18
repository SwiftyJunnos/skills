// Formerly a rejection program: a static global read.
static int counter = 1;
int f(int a) {
  return a + counter;
}
// lhl-case: f [1]
// lhl-case: f [2147483647]
