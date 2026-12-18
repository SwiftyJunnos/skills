// expect-reject: non-ASCII, escaped and $ names are not supported end to end
function \u0066(x: number): number {
  return x;
}
