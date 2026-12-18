/* For every identity of the four types with product of fixed parameters <= B: compute modulus M and class c,
   q = M/gcd(M,c-1). The identity is compatible with n = 1 (mod D) for D = non-L part of M iff q is a power of L.
   Records, for each odd prime L < LMAX, the classes mod L covered by identities with v_L(M) = 1. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef long long i64;
#define LMAX 200
static u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 inv(u64 e,u64 m){ i64 t=0,nt=1; i64 r=m,nr=e%m; while(nr){i64 q=r/nr,x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;} return (u64)(t<0?t+(i64)m:t);}
static char cov[LMAX][LMAX][4]; static u64 ex[LMAX][LMAX][4][3]; static long bad=0, lvlcnt[LMAX][4];
static const char*TN[4]={"I1","I2","II1","II2"};
static void rec(int t,u64 M,u64 c,u64 p1,u64 p2,u64 p3){
  u64 cm1=(c+M-1)%M, q=M/gcd(M,cm1);
  if(q==1){bad++; printf("CLASS 1 mod M: %s %llu %llu %llu\n",TN[t],p1,p2,p3); return;}
  u64 L=0; for(u64 f=3;f*f<=q;f+=2) if(q%f==0){L=f;break;} if(!L) L=q; if(L%2==0) return;
  u64 r=q; while(r%L==0) r/=L; if(r!=1) return;               /* q not a power of one odd prime */
  if(L>=LMAX) return; u64 m=M; int k=0; while(m%L==0){m/=L;k++;} if(k!=1) return;
  int cl=(int)(c%L); lvlcnt[L][t]++;
  if(!cov[L][cl][t]){cov[L][cl][t]=1; ex[L][cl][t][0]=p1; ex[L][cl][t][1]=p2; ex[L][cl][t][2]=p3;}
}
int main(int argc,char**av){ u64 B=strtoull(av[1],0,10);
 for(u64 a=1;a<=B;a++) for(u64 x=1;x<=B/a;x++){ u64 M=4*a*x;
  for(u64 e=1;e<=B/(a*x);e++){
   if((a+x)%e==0){ if(gcd(e,M)==1) rec(0,M,(M-inv(e,M))%M,a,x,e); rec(2,M,(M-e%M)%M,a,x,e); }
   if((4*a*a*x+1)%e==0) rec(1,M,(M-inv(e,M))%M,a,x,e);
   { u64 M2=M*e; rec(3,M2,(M2-(4*a*a*x+e)%M2)%M2,a,x,e); } } }
 printf("B=%llu, identities with class 1 mod M (would contradict the squares theorem): %ld\n",B,bad);
 for(int L=3;L<LMAX;L++){ int pr=1; for(int f=2;f*f<=L;f++) if(L%f==0) pr=0; if(!pr) continue;
  int nres=0,ncov=0,qrbad=0; printf("L=%d:",L);
  for(int t=0;t<4;t++){ printf(" %s={",TN[t]); for(int r=1;r<L;r++) if(cov[L][r][t]) printf("%d,",r); printf("}"); }
  printf("\n   union:");
  for(int r=1;r<L;r++){ int qr=0; for(int y=1;y<L;y++) if((y*y)%L==r) qr=1; int any=cov[L][r][0]|cov[L][r][1]|cov[L][r][2]|cov[L][r][3];
    if(!qr) nres++; if(any&&!qr) ncov++; if(any&&qr) qrbad++;
    if(any){ printf(" %d",r); for(int t=0;t<4;t++) if(cov[L][r][t]){printf("[%s %llu,%llu,%llu]",TN[t],ex[L][r][t][0],ex[L][r][t][1],ex[L][r][t][2]);break;} } }
  printf("\n   non-residues covered %d/%d%s; residue classes covered: %d%s; level-1 identities found per type %ld %ld %ld %ld\n",
    ncov,nres,ncov==nres?"  ALL":"",qrbad,qrbad?"  <-- CONTRADICTION":"",lvlcnt[L][0],lvlcnt[L][1],lvlcnt[L][2],lvlcnt[L][3]); }
 return 0;}
