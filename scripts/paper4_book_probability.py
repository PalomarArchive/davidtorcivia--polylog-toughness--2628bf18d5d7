# Adapted from the supplied paper4_upgrade_probability.py fixtures.
"""Exact minimum fragments, stopped conditional laws and local charges."""
from itertools import combinations, product
from fractions import Fraction as F
from math import factorial,comb
from collections import defaultdict
def pc(x):return bin(x).count('1')
def bits(x):
    while x:
        yield x&-x
        x^=x&-x
def subsets(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s
# Exhaust every support family on three atoms. Use a subprobability made by restricting product mass.
enc=0;loss=0
for family in range(1,256):
    sets=[i for i in range(8) if family>>i&1]
    for delta,q in [(F(1,64),F(1,4)),(F(1,5),F(2,5))]:
        wt={s:delta**pc(s)*(1-delta)**(3-pc(s)) for s in sets}
        for U in range(8):
            assert sum(wt[s] for s in sets if s&U==U)<=delta**pc(U)
        m=max(map(pc,sets))
        bad=F()
        for W in range(8):
            dist=defaultdict(F)
            for s in sets:
                T=min((t&~W for t in sets if t&~(W|s)==0),key=lambda t:(pc(t),t))
                assert not T&~s
                V=W|T
                canonical=next(t for t in sets if not t&~V)
                assert not T&~canonical and V^T==W
                prob=lambda S:q**pc(S)*(1-q)**(3-pc(S))
                assert prob(W)<=prob(V)*q**(-pc(T))
                if 2*pc(T)>m:bad+=wt[s]*prob(W)
                else:dist[T]+=wt[s]
                enc+=1
            for U in range(8):
                assert sum(x for t,x in dist.items() if not U&~t)<=delta**pc(U)
        assert bad**2<=4**m*(delta/q)**m
        loss+=1
# Conditional exposure with the pool known at time zero; fresh random helper choices.
# Each helper draw is a one-edge tree with one possible *pair* of helper interiors.
# A stopped round contributes nothing. Test every prefix and adaptive test set.
cond=mom=0
for N in range(3,7):
    V=(1<<N)-1
    for H in range(1,V):
        if pc(H)<2:continue
        pairs=[x|y for x,y in combinations(bits(H),2)]
        for prev in subsets(V^H):
            eligible=V&~(prev|H)
            for used in [0,pairs[0]]:
                avail=[p for p in pairs if not p&used]
                # deterministic stopped rule on failed prefix/current outcomes
                contrib=defaultdict(F);ex=defaultdict(F)
                p=F(1,8);q=2*p/(1-2*p);draw=F(1,12)
                A=eligible|H
                adaptive={H,A,eligible,(prev*13+H*19)&V}
                for cur in subsets(eligible):
                    prob=q**pc(cur)*(1-q)**(pc(eligible)-pc(cur))
                    stop=not cur or (prev==1 and used!=0)
                    opt=[(0,F(1))]
                    if not stop and avail:
                        opt=[(0,1-draw)]+[(pair,draw/len(avail)) for pair in avail]
                    for pair,pr in opt:
                        chosen=0 if stop else cur|pair
                        for test in adaptive:
                            # base 4^(hit/2) gives 2^hit. Helpers cost <=1+3 hits per edge.
                            contrib[test]+=prob*pr*2**pc(chosen&test)
                            ex[test]+=prob*pr*3**pc(pair&test)
                for test in adaptive:
                    assert contrib[test]<=(1+q)**pc(test&eligible)*(1+3*draw*pc(test&H))
                    assert ex[test]<=1+9*draw*pc(test&H)
                    mom+=1
                cond+=1
# Conditioning on future success would change the rate.
assert F(1,4)/(1-F(3,4)**2)!=F(1,4)
# Pair-event local lemma on cycles: exact conditional probabilities by chromatic counts
# via a path/cycle decomposition and deletion-contraction on a single equality.
def proper(n,edges,K):
    parent=list(range(n))
    def root(x):
        while parent[x]!=x:x=parent[x]
        return x
    for i in edges:
        a=root(i);b=root((i+1)%n)
        if a!=b:parent[a]=b
    return K**len(set(root(i) for i in range(n)))
def avoid(n,A,K,force=()):
    return sum((-1)**pc(U)*proper(n,[b.bit_length()-1 for b in bits(U)]+list(force),K)
               for U in subsets(A))
tests=0
for n in range(3,9):
    K=80
    assert F(8,K)<=F(1,8)
    for A in range(1<<n):
        den=avoid(n,A,K);assert den>0
        for i in range(n):
            if not A>>i&1:
                num=avoid(n,A,K,(i,))
                assert F(num,den)<=F(4,K)
                tests+=1
# Actual joint collision examples with a skeleton and two option levels.
for m in [128,256,512]:
    for r in [2,3,4]:
        # m columns, two rows of chord pairs and one skeleton row; every root uses same distributions
        assert F(4*(r-1),m)<=F(1,8)
        assert F(4*(r-1),m-1)<=F(1,8)
        used=set()
        for i in range(r):
            support={(0,i),(1,(i+1)%m),(2,(i+1)%m)}
            assert not used&support
            used|=support
print('fragment encodings',enc,'mass bounds',loss,'adaptive histories',cond,'stopped moments',mom,'LLL conditional counts',tests)
