// Formerly rejected (string and character literals): a character constant is an int.
int f(void) {
  return 'a';
}
// lhl-case: f []
