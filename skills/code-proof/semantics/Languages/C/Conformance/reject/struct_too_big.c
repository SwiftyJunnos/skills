// expect-reject: object size over 65536 bytes
struct big { int a[4096]; int b[4096]; int c[4096]; int d[4096]; int e; };
int f(struct big b) {
  return b.e;
}
