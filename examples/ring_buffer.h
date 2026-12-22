#ifndef RING_BUFFER_H
#define RING_BUFFER_H

#include <stddef.h>
#include <stdint.h>

#define RB_CAPACITY 8

typedef struct {
    uint32_t data[RB_CAPACITY];
    size_t   head;   /* index of the oldest element   */
    size_t   count;  /* number of elements stored      */
} ring_buffer;

void rb_init(ring_buffer *rb);
int  rb_push(ring_buffer *rb, uint32_t value);
int  rb_pop(ring_buffer *rb, uint32_t *out);
size_t rb_size(const ring_buffer *rb);

#endif
