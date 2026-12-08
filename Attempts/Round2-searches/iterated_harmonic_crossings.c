#include <stdio.h>
int main(){ long double H=0,h2=0,h3=0,h4=0; int c2=0,c3=0,c4=0;
 for(long n=1;n<=4000000000L;n++){ H+=1.0L/n; long double t2=1.0L/(n*H); h2+=t2; long double t3=t2/h2; h3+=t3; long double t4=t3/h3; h4+=t4;
  if(!c2&&h2>=2){printf("h2>=2 at n=%ld\n",n);c2=1;}
  if(h2>=3&&c2==1){printf("h2>=3 at n=%ld\n",n);c2=2;}
  if(!c3&&h3>=2){printf("h3>=2 at n=%ld\n",n);c3=1;}
  if(!c4&&h4>=2){printf("h4>=2 at n=%ld\n",n);c4=1;}
  if((n&(n-1))==0 && n>=1<<20) {printf("n=%ld h2=%Lf h3=%Lf h4=%Lf\n",n,h2,h3,h4); fflush(stdout);} }
}
