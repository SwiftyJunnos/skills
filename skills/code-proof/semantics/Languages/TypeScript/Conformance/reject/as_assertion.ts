// expect-reject: as (type assertions)
function f(x: number | null): number {
  return x as number;
}
