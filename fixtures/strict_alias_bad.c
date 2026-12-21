int strict_alias_bad(void) {
  long x = 42;
  return *(int *)&x;
}
