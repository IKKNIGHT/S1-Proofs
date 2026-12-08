# for "bad" primes p (p^2 | H_k for some k<p-1), decide whether v_p(h_2(p-1)) < 0 using arithmetic mod p^5
import sys
def check(p):
    M=p**5; H=0; terms={}
    for k in range(1,p):
        H=(H+pow(k,-1,M))%M
        e=0; h=H
        while h%p==0 and e<4: h//=p; e+=1
        if e>=1: terms[k]=(e,h)   # H_k = p^e * h (mod p^(5-e))
    emax=max(e for e,_ in terms.values())
    s=0
    for k,(e,h) in terms.items():
        if e==emax: s=(s+pow(k*h,-1,p))%p
    return emax,s,{k:e for k,(e,h) in terms.items() if e>=2}
for p in map(int,sys.argv[1:]): print(p,check(p))
