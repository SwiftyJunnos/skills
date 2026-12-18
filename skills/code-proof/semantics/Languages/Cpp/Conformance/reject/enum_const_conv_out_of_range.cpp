// expect-reject: conversion of 5 to enum Color outside its values 0..3
// A constant object's initializer converting a value outside the enum's values:
// undefined ([expr.static.cast]/10), even where clang folds it.
enum Color { R, G, B };
const Color kc = static_cast<Color>(5);
int f() { return kc; }
