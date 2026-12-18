// expect-reject: enum in a block
int f() { enum Color { Red, Green }; return Green; }
