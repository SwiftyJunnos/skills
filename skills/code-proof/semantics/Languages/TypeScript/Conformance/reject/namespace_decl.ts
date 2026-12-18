// expect-reject: namespaces (ModuleDeclaration)
namespace N {
  export type T = number;
}
function f(x: N.T): number {
  return x;
}
