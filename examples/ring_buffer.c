#include "ring_buffer.h"

void rb_init(ring_buffer *rb) {
    rb->head = 0;
    rb->count = 0;
    for (size_t i = 0; i < RB_CAPACITY; i++) {
        rb->data[i] = 0;
    }
}

/* Returns 1 on success, 0 if the buffer is full. */
int rb_push(ring_buffer *rb, uint32_t value) {
    if (rb->count == RB_CAPACITY) {
        return 0;
    }
    size_t tail = (rb->head + rb->count) % RB_CAPACITY;
    rb->data[tail] = value;
    rb->count++;
    return 1;
}

/* Returns 1 on success, 0 if the buffer is empty. */
int rb_pop(ring_buffer *rb, uint32_t *out) {
    if (rb->count == 0) {
        return 0;
    }
    *out = rb->data[rb->head];
    rb->head = (rb->head + 1) % RB_CAPACITY;
    rb->count--;
    return 1;
}

size_t rb_size(const ring_buffer *rb) {
    return rb->count;
}
