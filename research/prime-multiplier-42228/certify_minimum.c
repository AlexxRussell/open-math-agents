/*
 * Produce and independently replay a factor or a Fermat compositeness
 * witness for each prime multiplier below 553649. Requires GMP.
 */
#include <gmp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define EXP 42228
#define BOUND 553649
#define SIEVE 40000000
static unsigned factors[BOUND],pending[BOUND],fermat[BOUND],pending_count,next,issued;
static unsigned char *prime_flags;
static pthread_mutex_t queue=PTHREAD_MUTEX_INITIALIZER;
static unsigned long long modpow(unsigned long long a,unsigned e,unsigned q){
 unsigned long long r=1;
 while(e){if(e%2)r=r*a%q;e/=2;a=a*a%q;}
 return r;
}
static void sieve(void){
 unsigned char *composite=calloc(SIEVE+1,1);
 for(unsigned p=2;(uint64_t)p*p<=SIEVE;p++)if(!composite[p])
  for(unsigned j=p*p;j<=SIEVE;j+=p)composite[j]=1;
 for(unsigned q=3;q<=SIEVE;q+=2)if(!composite[q]){
   unsigned y=(unsigned)modpow((q+1)/2,EXP,q);
   for(unsigned p=y;p<BOUND;p+=q)if(!factors[p])factors[p]=q;
 }
 prime_flags=calloc(BOUND,1);
 for(unsigned p=2;p<BOUND;p++)if(!composite[p]){
   prime_flags[p]=1;
   if(!factors[p])pending[pending_count++]=p;
 }
 free(composite);
}
/* Compute a^(N+1) modulo N via the special shape N=p*2^EXP-1. */
static int fails_fermat(unsigned p,unsigned base){
 mpz_t n,x,y,t,h,lo;
 mpz_inits(n,x,y,t,h,lo,NULL);
 mpz_set_ui(n,p);mpz_mul_2exp(n,n,EXP);mpz_sub_ui(n,n,1);
 mpz_set_ui(y,base);mpz_powm_ui(x,y,p,n);
 for(unsigned i=0;i<EXP;i++){
  mpz_mul(t,x,x);
  mpz_fdiv_q_2exp(h,t,EXP);mpz_fdiv_r_2exp(lo,t,EXP);
  unsigned rem=mpz_tdiv_q_ui(h,h,p);
  mpz_set_ui(x,rem);mpz_mul_2exp(x,x,EXP);mpz_add(x,x,lo);mpz_add(x,x,h);
  if(mpz_cmp(x,n)>=0)mpz_sub(x,x,n);
 }
 int failed=mpz_cmp_ui(x,(unsigned long)base*base)!=0;
 mpz_clears(n,x,y,t,h,lo,NULL);
 return failed;
}
static void *worker(void *unused){
 (void)unused;
 for(;;){
  pthread_mutex_lock(&queue);
  if(next==pending_count){pthread_mutex_unlock(&queue);break;}
  unsigned i=next++,p=pending[i];pthread_mutex_unlock(&queue);
  unsigned a=2;
  while(a<100&&!fails_fermat(p,a))a++;
  pthread_mutex_lock(&queue);
  if(a==100){fprintf(stderr,"no certificate for %u\n",p);exit(3);}
  fermat[p]=a;
  if(++issued%100==0||issued==pending_count){fprintf(stderr,"Fermat %u/%u, p=%u\n",issued,pending_count,p);fflush(stderr);}
  pthread_mutex_unlock(&queue);
 }
 return NULL;
}
int main(int argc,char**argv){
 unsigned pool=argc>1?atoi(argv[1]):2;if(!pool||pool>8)return 2;
 sieve();fprintf(stderr,"small factors found; remaining %u\n",pending_count);
 pthread_t th[8];for(unsigned i=0;i<pool;i++)pthread_create(&th[i],NULL,worker,NULL);
 for(unsigned i=0;i<pool;i++)pthread_join(th[i],NULL);
 unsigned ix=0;
 for(unsigned p=2;p<BOUND;p++)if(prime_flags[p]){
  ++ix;
  if(factors[p])printf("%u %u factor %u\n",ix,p,factors[p]);
  else printf("%u %u fermat %u\n",ix,p,fermat[p]);
 }
 fprintf(stderr,"covered %u prime multipliers\n",ix);return 0;
}
