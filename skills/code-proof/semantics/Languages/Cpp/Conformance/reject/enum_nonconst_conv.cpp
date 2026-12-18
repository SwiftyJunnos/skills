// expect-reject: conversion of a non-constant to enum Color without a fixed underlying type
enum Color { Red, Green, Blue };
int f(int x) { Color c = static_cast<Color>(x); return c; }
