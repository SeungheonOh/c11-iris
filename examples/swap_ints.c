void swap(int *a, int *b) {
    int tmp = *a;
    *a = *b;
    *b = tmp;
}

int main(void) {
    int x = 11;
    int y = 31;
    swap(&x, &y);
    return x * 100 + y;
}
