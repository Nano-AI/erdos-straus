// All solutions (X, Y, Z) with X >= 2 of X*Y*Z = n + Y + Z, one per line.
// Used by cover_search.py, which adds the X = 1 solutions ((Y-1)(Z-1) = n+1)
// from the divisors of n+1. For X >= 2 the two smallest of X, Y, Z have
// product at most (2n+2)^(2/3), so three loops over pairs find every solution.
// Lines may repeat; the Python driver keeps a set.
//
// Build:  cc -O2 -o cover_search cover_search.c
// Usage:  ./cover_search n
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int main(int c, char**a){ u64 n=strtoull(a[1],0,10);
 u128 t=(u128)(2*n+2)*(2*n+2); u64 P=(u64)__builtin_cbrt((double)t)+2; while((u128)P*P*P>t) P--;
 for(u64 y=1;y<=P;y++) for(u64 z=1;z<=P/y;z++){u64 s=n+y+z,m=y*z; if(s%m==0 && s/m>=2) printf("%llu %llu %llu\n",s/m,y,z);}
 for(u64 x=2;x<=P;x++) for(u64 y=1;y<=P/x;y++){u64 m=x*y-1; if((n+y)%m==0) printf("%llu %llu %llu\n",x,y,(n+y)/m);}
 for(u64 x=2;x<=P;x++) for(u64 z=1;z<=P/x;z++){u64 m=x*z-1; if((n+z)%m==0) printf("%llu %llu %llu\n",x,(n+z)/m,z);}
 return 0;}
