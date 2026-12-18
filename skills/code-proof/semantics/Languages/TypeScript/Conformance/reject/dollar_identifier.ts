// expect-reject: non-ASCII, escaped and $ names are not supported end to end
function $f(x: number): number {
  return x;
}
