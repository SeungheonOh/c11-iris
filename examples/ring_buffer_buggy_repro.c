#include <stdio.h>
#include "ring_buffer.h"

static void rb_init_local(ring_buffer *rb) {
    rb->head = 0;
    rb->count = 0;
    for (size_t i = 0; i < RB_CAPACITY; i++) {
        rb->data[i] = 0;
    }
}

static int rb_push_buggy(ring_buffer *rb, uint32_t value) {
    if (rb->count == RB_CAPACITY) {
        return 0;
    }
    size_t tail = rb->head + rb->count; /* BUG: missing % RB_CAPACITY */
    rb->data[tail] = value;
    rb->count++;
    return 1;
}

static int rb_pop_local(ring_buffer *rb, uint32_t *out) {
    if (rb->count == 0) {
        return 0;
    }
    *out = rb->data[rb->head];
    rb->head = (rb->head + 1) % RB_CAPACITY;
    rb->count--;
    return 1;
}

int main(void) {
    ring_buffer rb;
    uint32_t out = 0;
    rb_init_local(&rb);
    for (uint32_t v = 1; v <= 8; v++) {
        rb_push_buggy(&rb, v);
    }
    rb_pop_local(&rb, &out);
    /* Now head == 1, count == 7: tail == 8 writes out of bounds. */
    rb_push_buggy(&rb, 9);
    printf("head == %zu, count == %zu\n", rb.head, rb.count);
    return 0;
}
