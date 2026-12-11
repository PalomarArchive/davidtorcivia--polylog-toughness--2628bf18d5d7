# Adapted from the supplied paper4_upgrade_selection.py fixtures.
# Inherited finite fixtures from the supplied Cannonball 1 verification suite.
"""Exact tests of the augmented chain argument and the tree mixture."""
from fractions import Fraction as Q
from itertools import combinations,product
from collections import defaultdict
from functools import lru_cache
def rank(cols):
    piv={}
    for w in cols:
        while w:
            b=w&-w
            if b in piv: w^=piv[b]
            else:
                piv[b]=w
                break
    return len(piv)
def bits(S):
    while S:
        yield S&-S
        S^=S&-S
def subs(S):
    A=S
    while True:
        yield A
        if not A: break
        A=(A-1)&S
def check_homology(faces,a):
    groups=defaultdict(list)
    for F in faces: groups[bin(F).count('1')].append(F)
    ranks=[]
    for k in range(a+1):
        if k==0: ranks.append(0); continue
        indices={F:i for i,F in enumerate(groups[k-1])}
        ranks.append(rank(sum(1<<indices[F^b] for b in bits(F)) for F in groups[k]))
    for k in range(a):
        assert ranks[k]+ranks[k+1]==len(groups[k])
ic=0
for n in range(1,6):
    E=list(combinations(range(n),2)); U=(1<<n)-1
    for code in range(1<<len(E)):
        N=[0]*n
        for j,(u,v) in enumerate(E):
            if code>>j&1:
                N[u]|=1<<v
                N[v]|=1<<u
        F=[]
        gamma=2*n+2
        for x in range(U+1):
            neighbors=0
            for b in bits(x): neighbors|=N[b.bit_length()-1]
            if not neighbors&x:F.append(x)
            if neighbors==U: gamma=min(gamma,bin(x).count('1'))
        check_homology(F,gamma//2)
        ic+=1
# Triangle with a doubled edge. Compute all dual projections.
inc=[3,5,6,3]
def proj_rank(A): return rank(inc[i] for i in range(4) if A>>i&1)
kernel=[x for x in range(16) if not any(sum((inc[i]>>j)&1 for i in range(4) if x>>i&1)%2 for j in range(3))]
dual=[sum(((v>>i)&1)<<j for j,v in enumerate(kernel)) for i in range(4)]
for A in range(16):
    r=rank(dual[i] for i in range(4) if A>>i&1)
    assert r==bin(A).count('1')+proj_rank(15^A)-2
    check_homology([B for B in subs(A) if rank(dual[i] for i in range(4) if B>>i&1)==bin(B).count('1')],r)
cert=0
for lists in product(range(4),repeat=4): # 0 empty or one of three resources
    ok=True
    for A in range(16):
        complement={lists[i] for i in range(4) if not (A>>i&1)}
        if 0 not in complement and len(complement)<2*(2-proj_rank(A)):
            ok=False;break
    if ok:
        assert any(inc[i]!=inc[j] and (not lists[i] or lists[i]!=lists[j]) for i,j in combinations(range(4),2))
        cert+=1
edges=[(1<<u)|(1<<v) for u,v in combinations(range(4),2)]
trees=[sum(1<<i for i in c) for c in combinations(range(6),3) if rank(edges[i] for i in c)==3]
assert len(trees)==16
@lru_cache(None)
def merge(A,B,p):
    if A==B:return {A:Q(1)}
    x=next(bits(A&~B))
    y=next(b for b in bits(B&~A) if (A^x^b) in trees and (B^x^b) in trees)
    out=defaultdict(Q)
    for T,q in merge(A^x^y,B,p).items():out[T]+=(1-p)*q
    for T,q in merge(A,B^x^y,p).items():out[T]+=p*q
    return dict(out)
checks=0
for A,B,p in product(trees,trees,[Q(1,2),Q(1,3)]):
    dist=merge(A,B,p)
    x=[p*((A>>i)&1)+(1-p)*((B>>i)&1) for i in range(6)]
    assert sum(dist.values())==1
    for Z in range(64):
        expected=sum(q for T,q in dist.items() if T&Z==Z)
        bound=Q(1)
        for i in range(6):
            if Z>>i&1:bound*=x[i]
        assert expected<=bound and (Z&(Z-1) or expected==bound)
        checks+=1
# Every categorical expansion into short paths has pointwise MST price identity
mst=0
for w in product(range(3),repeat=6):
    low=sum(3-rank(e for e,c in zip(edges,w) if c<=j) for j in range(2))
    opt=min(sum(c for i,c in enumerate(w) if T>>i&1) for T in trees)
    assert low==opt
    mst+=1
print('independence complexes',ic,'dual restrictions',16,'certified lists',cert,'joint moments',checks,'mst',mst)
