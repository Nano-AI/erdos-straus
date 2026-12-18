/* Task E, part 1: every identity of the four types with product of fixed parameters <= B, tested from the definitions.
   stdin: one n per line (decimal, n*B < 2^127). stdout: idx type p1 p2 p3 for each hit. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
int main(int c, char**av){ u64 B=strtoull(av[1],0,10); char buf[100]; int idx=0;
 while(fgets(buf,100,stdin)){ u128 n=0; for(char*p=buf;*p>='0'&&*p<='9';p++) n=n*10+(*p-'0');
  for(u64 a=1;a<=B;a++) for(u64 x=1;x<=B/a;x++){ u64 M=4*a*x; u64 r=(u64)(n%M);
   for(u64 e=1;e<=B/(a*x);e++){
    if((a+x)%e==0){                                  /* x plays b */
      if((r*e+1)%M==0) printf("%d I1 %llu %llu %llu\n",idx,a,x,e);
      if((r+e)%M==0) printf("%d II1 %llu %llu %llu\n",idx,a,x,e); }
    /* x plays d */
    if((r*e+1)%M==0){ u128 b=(n*e+1)/M; if((a+(u64)(b%e))%e==0) printf("%d I2 %llu %llu %llu\n",idx,a,x,e); }
    if((r+e)%M==0){ u128 b=(n+e)/M; if((a+(u64)(b%e))%e==0) printf("%d II2 %llu %llu %llu\n",idx,a,x,e); } } }
  idx++; }
 return 0;}
