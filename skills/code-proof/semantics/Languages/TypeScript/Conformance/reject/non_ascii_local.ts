// expect-reject: non-ASCII, escaped and $ names are not supported end to end
function f(x: number): number {
  const ü = x;
  return ü;
}
