// expect-reject: use of the pointer field next
struct node { int key; struct node *next; };
void step(struct node *n) { n->key = n->next->key; }
int f(int a) { struct node n = {a}; step(&n); return n.key; }
