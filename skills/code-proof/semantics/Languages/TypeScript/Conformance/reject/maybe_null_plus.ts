// expect-reject: TS18047
function f(a: number | null, b: number): number {
  const c = b > 0 ? a : 1;
  return c === null ? 0 : a + 1;
}
