int abs_diff(int a, int b) {
    if (a >= b) {
        return a - b;
    } else {
        return b - a;
    }
}

int main(void) {
    return abs_diff(10, 27);
}
