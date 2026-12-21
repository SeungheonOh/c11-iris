int sum_array(void) {
  int arr[3];
  arr[0] = 10;
  arr[1] = 20;
  arr[2] = 12;
  int s = 0;
  int i = 0;
  while (i < 3) {
    s = s + arr[i];
    i = i + 1;
  }
  return s;
}
