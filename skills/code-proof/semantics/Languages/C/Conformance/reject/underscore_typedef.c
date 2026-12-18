// expect-reject: reserved name _word
typedef unsigned int _word;
_word f(_word a) {
  return a;
}
