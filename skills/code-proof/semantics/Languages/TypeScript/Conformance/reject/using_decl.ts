// expect-reject: TS2318
function f(): number {
  using x = null;
  return 1;
}
