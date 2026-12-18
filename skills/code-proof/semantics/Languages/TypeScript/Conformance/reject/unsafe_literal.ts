// expect-reject: beyond 2^53 - 1 (unsafe integer)
function f(): number {
  return 9007199254740992;
}
