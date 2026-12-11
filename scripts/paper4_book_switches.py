# Adapted from the supplied paper4_upgrade_switches.py fixtures.
# Inherited finite fixtures from the supplied Cannonball 1 verification suite.
"""Reflection, paired switch replacement, chords, weights and adaptive sampling tests."""
from itertools import product,combinations
from fractions import Fraction as Q
from collections import defaultdict
def flatten(P):
    x=[a for p in P for a in p]
    assert len(x)==len(set(x))
    return set(x)
def check(base,plus,w):
    assert len(base)==len(plus)
    assert all(len(p)>=2 and p[0]==q[0] and p[-1]==q[-1] for p,q in zip(base,plus))
    B=flatten(base)
    assert w not in B and flatten(plus)==B|{w}
    for direction in [1,-1]:
        path=[v for j,p in enumerate(plus) for v in p[::(-direction if j%2 else direction)]]
        assert len(path)==len(B)+1 and len(set(path))==len(path)
def route(n,parity,pieces):
    A=defaultdict(list)
    def add(x,y,p):
        A[x].append((y,p))
        A[y].append((x,p[::-1]))
    for x in range(1,n//2):
        add(x,n-x,[('chord',x,j) for j in range(x%4)])
    for x in range(parity,n,2):
        y=(x+1)%n
        M=pieces[x]
        if y==0:M=M+['w']+pieces[n]
        add(x,y,M)
    seen=set()
    u=0
    ans=[u]
    while u!=n//2:
        seen.add(u)
        choices=[(v,p) for v,p in A[u] if v not in seen]
        assert len(choices)==1
        u,p=choices[0]
        ans+=p+[u]
    assert len(seen)==n-1
    return ans
def joint(a,salt):
    n=2*a
    P=[[('m',i,j) for j in range(1+(i+salt)%5)] for i in range(n+1)]
    base=[route(n,0,P)]
    plus=[route(n,1,P)]
    for i,piece in enumerate(P):
        for x in piece:
            e=[('left',x),('right',x)]
            through=e[:1]+[x]+e[1:]
            if i%2==0 and i<n:
                base.append(e);plus.append(through)
            else:
                base.append(through);plus.append(e)
    check(base,plus,'w')
    return len(plus)
pairs=0
for a,salt in product(range(1,151),range(5)):
    pairs+=joint(a,salt)
    L=[[] for _ in range(2*a+1)]
    check([route(2*a,0,L)],[route(2*a,1,L)],'w')
    # nested switch with internal vertex w restored on the side omitting it
    check([['s','w','t'],route(2*a,0,L)],[['s','W','t'],route(2*a,1,L)],'W')
# Overlapping choice banks. Compare a cover certificate directly with disjoint selection.
choices=[frozenset(e) for size in (0,1,2) for e in combinations(range(5),size)]
banks=[c for c in combinations(choices,3) if not any(c[0]&x for x in c[1:]) and not c[1]&c[2]]
cases=0
for A,B in product(banks,banks):
    for bad in [set()]+[{i} for i in range(5)]:
        surviving=[[S for S in bank if not S&bad] for bank in (A,B)]
        if all(len(e)>=2 for e in surviving):
            feasible=any(not x&y for x,y in product(*surviving))
            if min(max(map(len,e)) for e in surviving)<2 or any(len(e)==3 for e in surviving):
                assert feasible
            cases+=1
# Exact conditional label checks. The tested set depends on prefix answers.
histories=0
for N in range(1,6):
    dist=defaultdict(lambda:defaultdict(Q))
    probs=(Q(1,2),Q(1,8),Q(1,4),Q(1,8))
    for labels in product(range(4),repeat=N):
        q=Q(1)
        for a in labels:q*=probs[a]
        prefix=tuple(a if a in (1,2) else 0 for a in labels)
        selected=tuple(j for j,a in enumerate(prefix) if not a and (j+sum(prefix))%3!=2)
        dist[prefix][tuple(labels[j]==3 for j in selected)]+=q
    for prefix,d in dist.items():
        norm=sum(d.values())
        for x,y in d.items():
            assert y/norm==Q(1,5)**sum(x)*Q(4,5)**(len(x)-sum(x))
            histories+=1
print('expanded incidence path pairs',pairs,'local and nested switches',1500,'overlap instances',cases,'conditional outcomes',histories)
