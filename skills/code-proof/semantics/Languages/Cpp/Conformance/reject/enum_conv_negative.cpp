// expect-reject: conversion of -1 to enum Color outside its values 0..1
enum Color { Red, Green };
int f() { Color c = static_cast<Color>(-1); return c; }
