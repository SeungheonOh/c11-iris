#include <stddef.h>

int binary_search(const int *arr, size_t n, int target) {
  size_t lo = 0;
  size_t hi = n;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2;
    int x = arr[mid];
    if (x < target) {
      lo = mid + 1;
    } else if (x > target) {
      hi = mid;
    } else {
      return (int)mid;
    }
  }
  return -1;
}

int main(void) {
  int arr[7];
  arr[0] = 2;
  arr[1] = 5;
  arr[2] = 8;
  arr[3] = 12;
  arr[4] = 16;
  arr[5] = 23;
  arr[6] = 38;
  int idx1 = binary_search(arr, 7, 23);
  int idx2 = binary_search(arr, 7, 15);
  return idx1 * 10 + (idx2 + 2);
}
