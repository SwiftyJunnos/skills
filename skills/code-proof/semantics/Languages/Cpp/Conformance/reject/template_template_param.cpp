// expect-reject: TemplateTemplateParmDecl in function template
template <template <typename> class C> int g() { return 1; }
int f() { return 0; }
