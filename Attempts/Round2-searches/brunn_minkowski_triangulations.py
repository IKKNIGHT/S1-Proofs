import random, math, itertools, sys
def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(pts):
    p=sorted(set(pts))
    if len(p)<3: return p
    lo=[];up=[]
    for q in p:
        while len(lo)>=2 and cross(lo[-2],lo[-1],q)<=0: lo.pop()
        lo.append(q)
    for q in reversed(p):
        while len(up)>=2 and cross(up[-2],up[-1],q)<=0: up.pop()
        up.append(q)
    return lo[:-1]+up[:-1]
def tr(S):
    S=set(S); H=hull(S)
    if len(H)<3: return None
    n=len(H); b=0
    for q in S:
        for i in range(n):
            a,c=H[i],H[(i+1)%n]
            if cross(a,c,q)==0 and min(a[0],c[0])<=q[0]<=max(a[0],c[0]) and min(a[1],c[1])<=q[1]<=max(a[1],c[1]):
                b+=1;break
    return 2*len(S)-b-2
def sums(A,B): return {(a[0]+b[0],a[1]+b[1]) for a in A for b in B}
MINT=3
def slack(A,B):
    ta,tb=tr(A),tr(B)
    if ta is None or tb is None or min(ta,tb)<MINT: return None
    t=tr(sums(A,B))
    return t-(ta+tb+2*math.sqrt(ta*tb)), (ta,tb,t)
best=1e9
MINT=int(sys.argv[3]) if len(sys.argv)>3 else 3
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
K=int(sys.argv[2]) if len(sys.argv)>2 else 6
for it in range(200000):
    na=random.randint(4,12); nb=random.randint(4,12)
    A={(random.randint(0,K),random.randint(0,K)) for _ in range(na)}
    B={(random.randint(0,K),random.randint(0,K)) for _ in range(nb)}
    # local search
    r=slack(A,B)
    if r is None: continue
    s=r[0]
    for step in range(60):
        A2=set(A);B2=set(B)
        X=A2 if random.random()<.5 else B2
        m=random.random()
        if m<.4 and len(X)>3: X.discard(random.choice(list(X)))
        elif m<.7: X.add((random.randint(0,K),random.randint(0,K)))
        else:
            q=random.choice(list(X)); X.discard(q); X.add((q[0]+random.randint(-1,1),q[1]+random.randint(-1,1)))
        r2=slack(A2,B2)
        if r2 is None: continue
        if r2[0]<=s: A,B,s,r=A2,B2,r2[0],r2
    if s<best:
        best=s; print(best,r[1],sorted(A),sorted(B),flush=True)
    if s< -1e-9: print("COUNTEREXAMPLE",sorted(A),sorted(B)); break
