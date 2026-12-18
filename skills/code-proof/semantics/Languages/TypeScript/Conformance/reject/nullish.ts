// expect-reject: operator ?? (nullish coalescing)
function f(a: number | null): number {
  return a ?? 0;
}
