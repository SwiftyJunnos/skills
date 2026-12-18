// expect-reject: decorators (Decorator)
function dec(value: unknown, context: unknown): void {}
@dec
class C {}
function f(): number {
  return 1;
}
