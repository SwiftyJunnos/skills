// expect-reject: conversion from List to ArrayList
// A downcast can throw ClassCastException.
import java.util.ArrayList;
import java.util.List;
class CheckedCast {
    static int size(List<Long> xs) {
        ArrayList<Long> a = (ArrayList<Long>) xs;
        return a.size();
    }
}
