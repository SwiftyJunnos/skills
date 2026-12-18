// Formerly rejected: character constants in a static const table of char.
static const char digits[3] = {'0', '1', '2'};
int f(int i) { return digits[i]; }
// lhl-case: f [0]
// lhl-case: f [2]
// lhl-case: f [3]
