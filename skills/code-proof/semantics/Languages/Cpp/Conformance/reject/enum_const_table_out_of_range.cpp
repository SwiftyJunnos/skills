// expect-reject: conversion of 9 to enum Color outside its values 0..3
// An element of a constant table converting a value outside the enum's values.
enum Color { R, G, B };
static const Color t[2] = {R, static_cast<Color>(9)};
int f() { return t[1]; }
