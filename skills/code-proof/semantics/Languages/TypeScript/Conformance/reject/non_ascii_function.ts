// expect-reject: non-ASCII, escaped and $ names are not supported end to end
function é(x: number): number {
  return x + 1;
}
