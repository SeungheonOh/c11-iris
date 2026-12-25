#include <stddef.h>
#include <stdlib.h>

struct Node {
  int val;
  struct Node *next;
};

struct Node *list_push(struct Node *head, int v) {
  struct Node *n = malloc(sizeof(struct Node));
  if (!n) {
    return NULL;
  }
  n->val = v;
  n->next = head;
  return n;
}

int list_sum(const struct Node *head) {
  int total = 0;
  const struct Node *cur = head;
  while (cur != NULL) {
    total = total + cur->val;
    cur = cur->next;
  }
  return total;
}

struct Node *list_reverse(struct Node *head) {
  struct Node *prev = NULL;
  struct Node *cur = head;
  while (cur != NULL) {
    struct Node *nxt = cur->next;
    cur->next = prev;
    prev = cur;
    cur = nxt;
  }
  return prev;
}

void list_free(struct Node *head) {
  struct Node *cur = head;
  while (cur != NULL) {
    struct Node *nxt = cur->next;
    free(cur);
    cur = nxt;
  }
}

int main(void) {
  struct Node *n1 = list_push(NULL, 10);
  if (!n1) {
    return -1;
  }
  struct Node *n2 = list_push(n1, 20);
  if (!n2) {
    list_free(n1);
    return -1;
  }
  struct Node *n3 = list_push(n2, 30);
  if (!n3) {
    list_free(n2);
    return -1;
  }
  struct Node *rev = list_reverse(n3);
  int s = list_sum(rev);
  list_free(rev);
  return s;
}
