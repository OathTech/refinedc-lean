#include <stdlib.h>
int main(void){int*p=malloc(4);*p=5;int r=*p;free(p);return r;}
