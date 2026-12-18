// expect-reject: operand of + of type
function f(xs: number[]): number {
  const v = xs[0];
  if (v !== undefined) {
    return v + 1;
  }
  return 0;
}
