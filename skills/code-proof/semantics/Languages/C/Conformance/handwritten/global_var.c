// Formerly a rejection program: a global read.
int counter = 0;
int f(int a) {
  return a + counter;
}
// lhl-case: f [1]
// lhl-case: f [2147483647]
