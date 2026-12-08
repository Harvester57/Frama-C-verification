#include <stdio.h>
struct B { signed int x : 4; unsigned int y : 3; int z : 5; };
int main(void){
  struct B s = {7, 7, 15};
  s.x += 1; s.y += 1; s.z++;
  printf("%d %u %d\n", s.x, s.y, s.z);
  s.x = -8; s.x--; s.y = 0; s.y--; s.z -= 20;
  printf("%d %u %d\n", s.x, s.y, s.z);
  int r = s.x++ + ++s.y;
  printf("%d %d %u\n", r, s.x, s.y);
  int q = (s.x = 9);
  int w = (s.y += 13);
  printf("%d %d %d\n", q, w, s.x);
  return 0;
}
