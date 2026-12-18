// expect-reject: call chain stack weight
// One past the bound of handwritten/bounds_stack.c: 32 functions with 16 KiB arrays.

int h32(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = 0;
  return a[x % 4096] + r;
}

int h31(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h32(x + 1);
  return a[x % 4096] + r;
}

int h30(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h31(x + 1);
  return a[x % 4096] + r;
}

int h29(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h30(x + 1);
  return a[x % 4096] + r;
}

int h28(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h29(x + 1);
  return a[x % 4096] + r;
}

int h27(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h28(x + 1);
  return a[x % 4096] + r;
}

int h26(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h27(x + 1);
  return a[x % 4096] + r;
}

int h25(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h26(x + 1);
  return a[x % 4096] + r;
}

int h24(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h25(x + 1);
  return a[x % 4096] + r;
}

int h23(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h24(x + 1);
  return a[x % 4096] + r;
}

int h22(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h23(x + 1);
  return a[x % 4096] + r;
}

int h21(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h22(x + 1);
  return a[x % 4096] + r;
}

int h20(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h21(x + 1);
  return a[x % 4096] + r;
}

int h19(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h20(x + 1);
  return a[x % 4096] + r;
}

int h18(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h19(x + 1);
  return a[x % 4096] + r;
}

int h17(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h18(x + 1);
  return a[x % 4096] + r;
}

int h16(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h17(x + 1);
  return a[x % 4096] + r;
}

int h15(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h16(x + 1);
  return a[x % 4096] + r;
}

int h14(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h15(x + 1);
  return a[x % 4096] + r;
}

int h13(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h14(x + 1);
  return a[x % 4096] + r;
}

int h12(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h13(x + 1);
  return a[x % 4096] + r;
}

int h11(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h12(x + 1);
  return a[x % 4096] + r;
}

int h10(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h11(x + 1);
  return a[x % 4096] + r;
}

int h9(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h10(x + 1);
  return a[x % 4096] + r;
}

int h8(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h9(x + 1);
  return a[x % 4096] + r;
}

int h7(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h8(x + 1);
  return a[x % 4096] + r;
}

int h6(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h7(x + 1);
  return a[x % 4096] + r;
}

int h5(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h6(x + 1);
  return a[x % 4096] + r;
}

int h4(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h5(x + 1);
  return a[x % 4096] + r;
}

int h3(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h4(x + 1);
  return a[x % 4096] + r;
}

int h2(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h3(x + 1);
  return a[x % 4096] + r;
}

int h1(int x) {
  int a[4096] = {0};
  a[x % 4096] = x;
  int r = h2(x + 1);
  return a[x % 4096] + r;
}
