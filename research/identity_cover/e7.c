/* Task E, the three added families, from the definitions; product of the fixed parameters <= B.
   stdin: one n per line (decimal). stdout: idx type p1 p2 p3. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
int main(int c, char**av){ u64 B=strtoull(av[1],0,10); char buf[100]; int idx=0;
 while(fgets(buf,100,stdin)){ u128 n=0; for(char*p=buf;*p>='0'&&*p<='9';p++) n=n*10+(*p-'0');
  for(u64 x=1;x<=B;x++) for(u64 y=1;y<=B/x;y++){ u64 M=4*x*y; u64 r=(u64)(n%M);
   for(u64 z=1;z<=B/(x*y);z++){
    if((r+z)%M==0){ u128 q=(n+z)/M; u64 qm=(u64)(q%z);
      /* T1b (a,c,f)=(x,y,z): d=q ; T1c (c,d,f)=(x,y,z): a=q, d=y */
      if(((u128)4*x*x%z*qm+1)%z==0) printf("%d T1b %llu %llu %llu\n",idx,x,y,z);
      if(((u128)4*qm*qm%z*(y%z)+1)%z==0) printf("%d T1c %llu %llu %llu\n",idx,x,y,z); }
    /* T2b (a,c,d)=(x,y,z): f=4acd-1 */
    { u64 f=4*x*y*z-1; if(f>=2 && (n+4*x*x*z)%f==0) printf("%d T2b %llu %llu %llu\n",idx,x,y,z); } } }
  idx++; }
 return 0;}
