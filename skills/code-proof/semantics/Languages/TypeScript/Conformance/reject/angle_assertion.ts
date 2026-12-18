// expect-reject: type assertions (<T>e)
function f(x: number | null): number {
  return <number>x;
}
