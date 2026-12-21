#include <stddef.h>

void *malloc(size_t size);
void free(void *ptr);

/*
 * Retained scene-graph memory safety slice ported from Aristotle's Proscenium
 * target (`src/scene.c`: node_new, node_ref, node_unref, detach, attach_before,
 * destroy_node, scene_init, scene_finish).
 *
 * LP64 layout of `struct Node` (56 bytes, align 8, zero padding):
 *   0: int id
 *   4: int references
 *   8: int state          (0 = NODE_LIVE, 1 = NODE_REMOVED, 2 = NODE_EXITING, 3 = NODE_DEAD)
 *  12: int active
 *  16: struct Node *parent
 *  24: struct Node *first_child
 *  32: struct Node *last_child
 *  40: struct Node *previous
 *  48: struct Node *next
 */
struct Node {
    int id;
    int references;
    int state;
    int active;
    struct Node *parent;
    struct Node *first_child;
    struct Node *last_child;
    struct Node *previous;
    struct Node *next;
};

struct Scene {
    struct Node root;
};

void scene_init(struct Scene *s) {
    s->root.id = 0;
    s->root.references = 1;
    s->root.state = 0;
    s->root.active = 0;
    s->root.parent = NULL;
    s->root.first_child = NULL;
    s->root.last_child = NULL;
    s->root.previous = NULL;
    s->root.next = NULL;
}

struct Node *node_new(int id) {
    struct Node *n = (struct Node *)malloc(sizeof(struct Node));
    if (n == NULL) {
        return NULL;
    }
    n->id = id;
    n->references = 1;
    n->state = 0;
    n->active = 0;
    n->parent = NULL;
    n->first_child = NULL;
    n->last_child = NULL;
    n->previous = NULL;
    n->next = NULL;
    return n;
}

void node_ref(struct Node *n) {
    n->references = n->references + 1;
}

void node_unref(struct Node *n) {
    int r = n->references - 1;
    n->references = r;
    if (r == 0) {
        free(n);
    }
}

void attach_last(struct Node *parent, struct Node *n) {
    struct Node *prev = parent->last_child;
    n->parent = parent;
    n->next = NULL;
    n->previous = prev;
    if (prev != NULL) {
        prev->next = n;
    } else {
        parent->first_child = n;
    }
    parent->last_child = n;
}

void detach(struct Node *n) {
    struct Node *parent = n->parent;
    if (parent == NULL) {
        return;
    }
    struct Node *prev = n->previous;
    struct Node *next = n->next;
    if (prev != NULL) {
        prev->next = next;
    } else {
        parent->first_child = next;
    }
    if (next != NULL) {
        next->previous = prev;
    } else {
        parent->last_child = prev;
    }
    n->parent = NULL;
    n->previous = NULL;
    n->next = NULL;
}

void destroy_node(struct Node *n) {
    detach(n);
    n->state = 3;
    n->active = 0;
    n->parent = NULL;
    n->first_child = NULL;
    n->last_child = NULL;
    n->previous = NULL;
    n->next = NULL;
    node_unref(n);
}

void scene_finish(struct Scene *s) {
    while (s->root.first_child != NULL) {
        destroy_node(s->root.first_child);
    }
}

int main(void) {
    struct Scene s;
    scene_init(&s);
    int count = 0;
    struct Node *a = node_new(1);
    if (a != NULL) {
        node_ref(a);
        node_unref(a);
        attach_last(&s.root, a);
        count = count + 1;
    }
    struct Node *b = node_new(2);
    if (b != NULL) {
        attach_last(&s.root, b);
        count = count + 1;
    }
    scene_finish(&s);
    return count;
}
