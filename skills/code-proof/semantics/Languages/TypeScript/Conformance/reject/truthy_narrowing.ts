// expect-reject: operand of + of type
function f(x: number | null): number {
  if (x) {
    return x + 1;
  }
  return 0;
}
