// expect-reject: non-null assertions (!)
function f(x: number | null): number {
  return x!;
}
