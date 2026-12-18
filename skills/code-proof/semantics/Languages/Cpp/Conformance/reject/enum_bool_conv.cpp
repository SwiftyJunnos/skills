// expect-reject: conversion of a non-constant to enum Color without a fixed underlying type
enum Color { Red, Green };
int f() { Color c = static_cast<Color>(true); return c; }
