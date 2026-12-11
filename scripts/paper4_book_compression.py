# Adapted from the supplied paper4_upgrade_compression.py fixtures.
# Inherited finite fixtures from the supplied Cannonball 1 verification suite.
"""Uniform deletion and shortening arguments in small models."""
from itertools import combinations,product
from fractions import Fraction as Q
from heapq import heapify,heappop,heappush
def subsets(X):
    for j in range(len(X)+1):
        for z in combinations(sorted(X),j):yield set(z)
def union(N,A):return set().union(*(N[i] for i in A))
def indep(N,S):
    return not (union(N,S)&S)
def comps(N,S):
    R=S.copy();c=0
    while R:
        c+=1
        q={R.pop()}
        while q:
            x=q.pop()
            fresh=N[x]&R
            q|=fresh
            R-=fresh
    return c
def edges(N,x,y):
    N[x].add(y);N[y].add(x)
mis=counts=0
n=5;V=set(range(n))
E=list(combinations(range(n),2))
for code in range(1<<len(E)):
    N=[set() for _ in range(n)]
    for j,(x,y) in enumerate(E):
        if code>>j&1:edges(N,x,y)
    I=[A for A in subsets(V) if indep(N,A)]
    M=max(I,key=len)
    for A in I:
        if not A&M:
            assert len(union(N,A)&M)>=len(A)
            mis+=1
    # Use the exact sample ratios of a small instance in the greedy proof.
    for b in range(n):
        B={b};A=V-B
        h=min(Q(len(union(N,J)&A),len(J)) for J in I if J)
        if not h:continue
        threshold=2
        ratios=[Q(len(union(N,J)&B),len(union(N,J)&A))
                for J in subsets(V) if J and len(union(N,J))>=threshold*len(J)
                and union(N,J)&A]
        coeff=max(ratios+[Q(0)])+threshold/h
        for X in subsets(A):
            U={v for v in B if N[v]&A<=X}
            assert len(U)<=coeff*len(X)
            counts+=1
# A graph with many opportunities for a deficiency set depending on the exposed host.
def fixtures(n):
    A=set(range(40*n))
    B=set(range(40*n,41*n))
    N=[set() for i in A|B]
    for j,x in enumerate(sorted(B)):
        for y in range(40*j,40*(j+1)):edges(N,x,y)
    # Extra edges in B. Their presence need not respect the order of deleting violations.
    for x,y in combinations(sorted(B),2):
        if (x+y)%3:edges(N,x,y)
    for z in product([0,1,2],repeat=n):
        U=set().union(*(set(range(40*j,40*(j+1)-e)) for j,e in enumerate(z)))
        lost=set();left=B.copy()
        while True:
            W=next((J for J in subsets(left) if J and indep(N,J)
                  and len(union(N,J)&(A-U))<2*len(J)),None)
            if W is None:break
            lost|=W;left-=W
        X=U|(union(N,lost)&A)
        doomed={v for v in B if N[v]&A<=X}
        assert len(doomed)*16<=len(X) and len(lost)*14<=len(U)
        assert all(len(union(N,J)&(A-U))>=2*len(J) for J in subsets(left) if indep(N,J))
        yield 1
def tree(code):
    n=len(code)+2
    deg=[1+code.count(i) for i in range(n)]
    H=[i for i in range(n) if deg[i]==1];heapify(H)
    N=[set() for _ in range(n)]
    for x in code:
        y=heappop(H)
        edges(N,x,y)
        deg[x]-=1
        if deg[x]==1:heappush(H,x)
    edges(N,*H)
    return N
def between(N,x,y):
    for t in N[x]:
        R={x,t};Q=[t]
        while Q:
            u=Q.pop()
            if u==y:return t
            for z in N[u]-R:
                R.add(z);Q.append(z)
    raise ValueError
tries=trims=marked=0
for n in range(2,8):
    V=set(range(n))
    for code in product(range(n),repeat=n-2):
        N=tree(code);tries+=1
        req={x for x in V if len(N[x])==1}
        C={x for x in V if len(N[x])==2}
        mid={x for x in C if N[x]<=C}
        assert len(V-mid)<=6*len(req)
        for x,y in combinations(mid,2):
            if x in N[y]:continue
            z=between(N,x,y)
            assert z in C-{x,y}
            M=[S.copy() for S in N]
            edges(M,x,y)
            for q in M[z]:M[q].remove(z)
            M[z]=set()
            assert comps(M,V-{z})==1 and sum(map(len,M))==2*(n-2)
            assert max(map(len,M))<=max(3,max(map(len,N)))
            trims+=1
        if n>6:continue
        def recurse(x,p):
            count=int(x in active);pairs=0
            for y in N[x]-{p}:
                c,e=recurse(y,x)
                count+=c;pairs+=e
            if count>=2:return 0,pairs+1
            return count,pairs
        for active in subsets(V):
            if len(active)<2:continue
            _,q=recurse(0,-1)
            assert 2*(max(map(len,N))+1)*q>=len(active)
            marked+=1
print('maximum-set tests',mis,'one-sided estimates',counts,'deficiency fixtures',sum(sum(fixtures(n)) for n in range(1,7)),'trees',tries,'shortcuts',trims,'marked tree pairs',marked)
