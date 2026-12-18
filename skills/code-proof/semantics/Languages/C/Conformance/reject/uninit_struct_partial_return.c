// expect-reject: read of d, which may be uninitialised
struct dw { unsigned low; unsigned high; };
struct dw f(unsigned x) {
  struct dw d;
  d.low = x;
  return d;
}
