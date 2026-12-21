#include <stddef.h>

void *malloc(size_t size);
void free(void *ptr);

struct Pair {
    int x;
    int y;
};

int main(void) {
    struct Pair *p = (struct Pair *)malloc(sizeof(struct Pair));
    if (!p) {
        return -1;
    }
    p->x = 17;
    p->y = 25;
    int sum = p->x + p->y;
    free(p);
    return sum;
}
