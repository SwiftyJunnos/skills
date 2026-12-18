// expect-reject: call chain deeper than 64
// One past the bound of handwritten/bounds_depth.c: 65 functions.

int d65(int x) {
  return x;
}

int d64(int x) {
  return d65(x + 1);
}

int d63(int x) {
  return d64(x + 1);
}

int d62(int x) {
  return d63(x + 1);
}

int d61(int x) {
  return d62(x + 1);
}

int d60(int x) {
  return d61(x + 1);
}

int d59(int x) {
  return d60(x + 1);
}

int d58(int x) {
  return d59(x + 1);
}

int d57(int x) {
  return d58(x + 1);
}

int d56(int x) {
  return d57(x + 1);
}

int d55(int x) {
  return d56(x + 1);
}

int d54(int x) {
  return d55(x + 1);
}

int d53(int x) {
  return d54(x + 1);
}

int d52(int x) {
  return d53(x + 1);
}

int d51(int x) {
  return d52(x + 1);
}

int d50(int x) {
  return d51(x + 1);
}

int d49(int x) {
  return d50(x + 1);
}

int d48(int x) {
  return d49(x + 1);
}

int d47(int x) {
  return d48(x + 1);
}

int d46(int x) {
  return d47(x + 1);
}

int d45(int x) {
  return d46(x + 1);
}

int d44(int x) {
  return d45(x + 1);
}

int d43(int x) {
  return d44(x + 1);
}

int d42(int x) {
  return d43(x + 1);
}

int d41(int x) {
  return d42(x + 1);
}

int d40(int x) {
  return d41(x + 1);
}

int d39(int x) {
  return d40(x + 1);
}

int d38(int x) {
  return d39(x + 1);
}

int d37(int x) {
  return d38(x + 1);
}

int d36(int x) {
  return d37(x + 1);
}

int d35(int x) {
  return d36(x + 1);
}

int d34(int x) {
  return d35(x + 1);
}

int d33(int x) {
  return d34(x + 1);
}

int d32(int x) {
  return d33(x + 1);
}

int d31(int x) {
  return d32(x + 1);
}

int d30(int x) {
  return d31(x + 1);
}

int d29(int x) {
  return d30(x + 1);
}

int d28(int x) {
  return d29(x + 1);
}

int d27(int x) {
  return d28(x + 1);
}

int d26(int x) {
  return d27(x + 1);
}

int d25(int x) {
  return d26(x + 1);
}

int d24(int x) {
  return d25(x + 1);
}

int d23(int x) {
  return d24(x + 1);
}

int d22(int x) {
  return d23(x + 1);
}

int d21(int x) {
  return d22(x + 1);
}

int d20(int x) {
  return d21(x + 1);
}

int d19(int x) {
  return d20(x + 1);
}

int d18(int x) {
  return d19(x + 1);
}

int d17(int x) {
  return d18(x + 1);
}

int d16(int x) {
  return d17(x + 1);
}

int d15(int x) {
  return d16(x + 1);
}

int d14(int x) {
  return d15(x + 1);
}

int d13(int x) {
  return d14(x + 1);
}

int d12(int x) {
  return d13(x + 1);
}

int d11(int x) {
  return d12(x + 1);
}

int d10(int x) {
  return d11(x + 1);
}

int d9(int x) {
  return d10(x + 1);
}

int d8(int x) {
  return d9(x + 1);
}

int d7(int x) {
  return d8(x + 1);
}

int d6(int x) {
  return d7(x + 1);
}

int d5(int x) {
  return d6(x + 1);
}

int d4(int x) {
  return d5(x + 1);
}

int d3(int x) {
  return d4(x + 1);
}

int d2(int x) {
  return d3(x + 1);
}

int d1(int x) {
  return d2(x + 1);
}
