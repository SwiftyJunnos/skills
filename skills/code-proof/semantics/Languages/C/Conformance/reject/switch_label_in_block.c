// expect-reject: case or default label not directly in a switch body
int f(int x) {
  int r = 0;
  switch (x) {
    case 0:
      if (r == 0) {
        case 1: r = 5;
      }
      break;
    default: r = 1;
  }
  return r;
}
