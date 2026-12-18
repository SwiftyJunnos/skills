// expect-reject: shadows a function or reserved name
function f(x: number): number {
  const Math = x;
  return Math;
}
