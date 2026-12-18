// expect-reject: case or default label not directly in a switch body's statement list
int f(int x, bool b) {
  int r = 0;
  switch (x) {
    case 0:
      if (b) { default: r = 5; }
  }
  return r;
}
