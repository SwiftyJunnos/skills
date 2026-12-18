// expect-reject: rest elements
function f(...xs: number[]): number {
  return xs.length;
}
