int goto_cleanup(void) {
  int res = 0;
  {
    int tmp = 99;
    res = tmp;
    goto done;
  }
done:
  return res;
}
