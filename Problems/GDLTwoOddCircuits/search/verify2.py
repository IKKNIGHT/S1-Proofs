from fam3 import zigorder, diffs
def rule1(a,b):  # b ≡ 1 mod 4
    n=a+b; x=2*((a+1)//4); y=a-x
    S=set(range(1,x+1))|set(range(n-y+1,n+1)); T=set(range(1,n+1))-S
    A=zigorder(S); B=zigorder(T); return A,B,diffs(A)+[-v for v in diffs(B)]
def rule2(a,b):  # a,b ≡ 3 mod 4
    n=a+b; x=(a-3)//2; y=a-x
    base=set(range(1,x+1))|set(range(n-y+1,n+1))
    S=(base-{n-y+2})|{x+3}; T=set(range(1,n+1))-S
    A=zigorder(S); B=zigorder(T); return A,B,diffs(A)+diffs(B)
bad=[]
for a in range(3,402,2):
    for b in range(3,402,2):
        if b%4==1: d=rule1(a,b)[2]
        elif a%4==1: d=rule1(b,a)[2]
        elif (a,b)==(3,3): continue
        else: d=rule2(a,b)[2]
        if len(set(d))!=a+b: bad.append((a,b))
print("bad",bad)
for ab in [(3,7),(7,7),(7,3),(11,7)]: print(ab, rule2(*ab)[:2])
