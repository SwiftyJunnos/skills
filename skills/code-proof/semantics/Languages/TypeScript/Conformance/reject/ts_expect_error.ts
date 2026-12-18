// expect-reject: line 3: TypeScript comment directive ts-expect-error
function f(): number {
  // @ts-expect-error
  return true;
}
