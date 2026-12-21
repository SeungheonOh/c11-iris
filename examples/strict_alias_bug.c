int main(void) {
    long x = 42;
    int *p = (int *)&x;
    return *p;
}
