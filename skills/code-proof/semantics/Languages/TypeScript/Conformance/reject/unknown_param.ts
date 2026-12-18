// expect-reject: unknown
function f(x: unknown): boolean {
  return x === null;
}
