// expect-reject: any (AnyKeyword)
function f(x: number): number {
  const y: any = x;
  return y;
}
