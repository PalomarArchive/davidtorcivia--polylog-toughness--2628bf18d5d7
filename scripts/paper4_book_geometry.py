# Adapted from the supplied paper4_upgrade_geometry.py fixtures.
# Inherited finite fixtures from the supplied Cannonball 1 verification suite.
"""Rational checks of multiscale geometry, hitting after seed loss and switch estimates."""
from fractions import Fraction as Q
from itertools import product,combinations
from heapq import heappop,heappush
def count(G,S):
    S=set(S);c=0
    while S:
        x=S.pop();c+=1
        R={x}
        while R:
            x=R.pop()
            R|=G[x]&S
            S-=G[x]
    return c
def subs(S):
    for j in range(len(S)+1):
        for P in combinations(sorted(S),j):yield set(P)
# Map surviving vertices to surviving seed neighbors after every seed/helper deletion.
Gtests=maps=0
V=set(range(5));E=list(combinations(V,2))
for code in range(1<<len(E)):
    G=[set() for _ in V]
    for j,(a,b) in enumerate(E):
        if code>>j&1:G[a].add(b);G[b].add(a)
    for S in combinations(range(5),3):
        S=set(S);H=V-S
        if any(not G[x]&S for x in H):continue
        Gtests+=1
        for X,Z in product(subs(S),subs(H)):
            T=S-X
            ok={x for x in H-Z if G[x]&T}
            U=ok|T
            rep={v:v if v in T else min(G[v]&T) for v in U}
            F=[set() for v in V]
            for x in U:
                for y in G[x]&U:
                    a,b=rep[x],rep[y]
                    if a==b:continue
                    route=[a]+([x] if x in ok else [])+([y] if y in ok else [])+[b]
                    assert len(set(route))==len(route)<=4
                    assert all(v in G[u] for u,v in zip(route,route[1:]))
                    F[a].add(b)
            assert count(F,S)<=len(X)+count(G,U)
            maps+=1
# Asymptotic scales x=2^j. Use j/2 < log x < j and q <= x/(1000 j).
scales=0
for j in range(30,1401):
    x=2**j;k=64*x**10;d=x**80
    q=x//(1000*j)
    assert (2*q+1)*82*j<x//2 and 84*(q+1)*j<x//2
    assert 4*x**12*k*32<x**30 and k*k*16<x**30
    assert (82*q+30)*j<x//2
    assert (4*x**12+2)*j*32<d
    assert (x//(2000*j))>16
    scales+=1
rank=0
for q in range(4,320):
    for p in range(1,q+1):
        assert max(3*p,3*(q-2*p-1))>=q-1
        assert 2*((q-1)//2+1)==2*((q+1)//2)>=q
        rank+=1
print('seeded graphs',Gtests,'maps',maps,'block scales',scales,'rank checks',rank)
