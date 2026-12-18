// expect-reject: case or default label not directly in a switch body
int f(int n) {
  int s = 0;
  switch (n % 2) {
    case 0: do { s++;
    case 1: s++;
            n -= 2; } while (n > 0);
  }
  return s;
}
