// expect-reject: case or default label not directly in a switch body's statement list
int f(int x) {
  int r = 0;
  switch (x) {
    case 0: { r = 1; case 1: r += 2; }
  }
  return r;
}
