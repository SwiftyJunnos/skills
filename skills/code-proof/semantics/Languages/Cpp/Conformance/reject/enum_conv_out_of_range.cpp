// expect-reject: conversion of 4 to enum Color outside its values 0..3
enum Color { Red, Green, Blue };
int f() { Color c = static_cast<Color>(4); return c; }
