int sum_array(void) {
    int a[4] = {10, 20, 30, 40};
    int total = 0;
    for (int i = 0; i < 4; i++) {
        total += a[i];
    }
    return total;
}

int main(void) {
    return sum_array();
}
