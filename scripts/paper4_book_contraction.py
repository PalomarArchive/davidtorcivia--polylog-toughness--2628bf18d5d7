# Adapted from the supplied paper4_upgrade_contraction.py fixtures.
# Inherited finite fixtures from the supplied Cannonball 1 verification suite.
"""Small exact audits for marked pieces, repeated marks and deletion pricing."""
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as Q
def subs(A):
    for j in range(len(A)+1):
        yield from map(frozenset,combinations(A,j))
def possible(N,h,K):
    def rec(i,used):
        if i==len(N):return True
        return any(rec(i+1,used+Counter(S)) for S in combinations(N[i],h)
                   if all(used[y]<K for y in S))
    return rec(0,Counter())
flow=qual=0
R=range(3);F=range(4)
subR=list(subs(R));subF=list(subs(F))
for N in product(subF,repeat=3):
    for h,K in ((1,1),(2,2),(1,2)):
        # Min over sink choices for each fixed set of source-side roots
        cuts=all(sum(min(K,sum(v in N[i] for i in X)) for v in F)>=h*len(X) for X in subR)
        assert possible(N,h,K)==cuts
        flow+=1
        for code in [0,3,7]:
            E=[e for j,e in enumerate(combinations(R,2)) if code>>j&1]
            I=[X for X in subR if not any(x in X and y in X for x,y in E)]
            if any(K*max(len(J) for J in I if J<=X)<len(X) for X in subR):continue
            if all(len(set().union(*(N[i] for i in J)))>=2*h*len(J) for J in I):
                assert cuts
                qual+=1
forests=0
for n in range(1,8):
    for kind in (0,1,2):
        parent=[None]+[(0 if kind==0 else (i-1 if kind==1 else (i-1)//2)) for i in range(1,n)]
        delta=max([parent.count(i)+(i>0) for i in range(n)]+[1])
        for z in [set()]+[{i} for i in range(n)]:
            for wt in product(range(3),repeat=n):
                P=[{i} if i not in z else set() for i in range(n)]
                closed=[];roots=0
                for i in reversed(range(n)):
                    if i in z:continue
                    top=parent[i] is None or parent[i] in z
                    roots+=top
                    if top or sum(wt[v] for v in P[i])>=3:closed.append(P[i])
                    else:P[parent[i]]|=P[i]
                assert set().union(*closed)==set(range(n))-z
                assert sum(map(len,closed))==n-len(z)
                assert roots<=1+delta*len(z)
                assert all(sum(wt[v] for v in A)<=(delta+1)*3 for A in closed)
                assert 3*(len(closed)-roots)<=sum(wt)
                forests+=1
# Deletion rule scaled to a ratio one. Menus here are one of several resource sets.
# Check monotonicity/earliest failure and the integrated price inequality on every survivor.
pricing=deletions=0
V=frozenset(range(4))
for code in range(4096):
    N={i:[frozenset([j]) for j in V-{i} if code>>(3*i+j-(j>i))&1] for i in V}
    W=V
    removed=[]
    def bad(W,Z):return frozenset(i for i in W-Z if not any(M<=W-Z for M in N[i]))
    while True:
        z=next((Z for Z in subs(W) if len(bad(W,Z))>len(Z)),None)
        if z is None:break
        b=bad(W,z)
        removed.append((z,b))
        W=W-z-b
    B=frozenset().union(*(b for z,b in removed))
    assert sum(len(z) for z,b in removed)<=len(B)
    for A in subs(B):
        if not A:continue
        root=next(i for z,b in removed for i in b if i in A)
        assert not any(M<=A for M in N[root])
    deletions+=1
    for y in product(range(3),repeat=len(W)):
        price=dict(zip(W,y))
        c=sum(min(sum(price[v] for v in M) for M in N[i] if M<=W) for i in W)
        assert c<=2*sum(y)
        pricing+=1
print('flow cuts',flow,'certified marking inputs',qual,'weighted forests',forests,'deletion instances',deletions,'prices',pricing)
