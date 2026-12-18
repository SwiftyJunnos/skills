// expect-reject: conversion of 1 to enum One outside its values 0..0
// A constant `true` converted to an enum whose only value is 0.
enum One { A };
const One k = static_cast<One>(true);
int f() { return k; }
