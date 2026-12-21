#include <stdlib.h>

struct Pair {
  char a;
  int b;
};

int pair_alloc(void) {
  struct Pair *p = (struct Pair *)malloc(sizeof(struct Pair));
  if (p == 0) {
    return -1;
  }
  p->a = 7;
  p->b = 35;
  int r = (int)p->a + p->b;
  free(p);
  return r;
}
