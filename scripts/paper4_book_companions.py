# Adapted from the supplied paper4_upgrade_companions.py fixtures.
"""Binary span by exact enumeration, two-hop projected options and bounded arrows."""
from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import comb
def pc(x):return bin(x).count('1')
def subs(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s
def rank(A):
    p={}
    for x in A:
        while x:
            y=x&-x
            if y in p:x^=p[y]
            else:
                p[y]=x;break
    return len(p)
def cycles(n,idx):
    for a in permutations(range(1,n)):
        if a[0]>a[-1]:continue
        C=(0,)+a+(0,)
        yield sum(idx[i,j] for i,j in zip(C,C[1:]))
ranks=diff=0
for n in range(3,10):
    E=list(combinations(range(n),2))
    idx={p:1<<i for i,e in enumerate(E) for p in (e,e[::-1])}
    V=(1<<len(E))-1
    H=list(cycles(n,idx))
    # All Hamilton differences in K_n. Also delete each single edge in orders at least five.
    for A in [V]+([V^idx[e] for e in E] if 5<=n<=8 else []):
        C=[h for h in H if h&A==h]
        assert rank(C)==pc(A)-n+(n%2)
        assert rank(h^C[0] for h in C)==pc(A)-n
        ranks+=1
        if n<=7:
            pairs={h^g for h,g in combinations(C,2)}
            for j in range(4,n+1,2):
                for R in combinations(range(n),j):
                    subidx={(i,k):idx[R[i],R[k]] for i in range(j) for k in range(j) if i!=k}
                    for c in cycles(j,subidx):
                        if c&A==c:
                            assert c in pairs
                            diff+=1
# Span of 4-terminal differences x A y C w B z D x versus z A y C w B x D z.
# The four nonempty interiors are fixed distinct singleton vertices in this audit.
identities=0
for n in [8,9,10]:
    E=list(combinations(range(n),2))
    edge={(x,y):1<<i for i,e in enumerate(E) for x,y in (e,e[::-1])}
    rows=[]
    for x,z,y,w in permutations(range(n),4):
        free=[v for v in range(n) if v not in (x,z,y,w)]
        for a,b in permutations(free,2):
            c,d=[j for j in free if j!=a and j!=b][:2]
            spare=[j for j in free if j not in (a,b,c,d)]
            def order(x,z,shortcut):
                return [x]+([] if shortcut else [a])+[y,c]+spare+([a] if shortcut else [])+[w,b,z,d,x]
            def H(v):
                assert sorted(v[:-1])==list(range(n)) and v[0]==v[-1]
                return sum(edge[i,j] for i,j in zip(v,v[1:]))
            for shortcut in (False,True):
                u=y if shortcut else a
                row=H(order(x,z,shortcut))^H(order(z,x,shortcut))
                assert row==edge[x,u]^edge[z,u]^edge[x,b]^edge[z,b]
                rows.append(row);identities+=1
    assert rank(rows)==len(E)-n
# Every independent expansion certificate in small graphs implies the capped arrow cuts.
flows=0;arrows=0
for n in [3,4,5,6]:
    E=list(combinations(range(n),2));V=(1<<n)-1
    for code in range(1<<len(E)):
        G=[0]*n
        for j,(a,b) in enumerate(E):
            if code>>j&1:G[a]|=1<<b;G[b]|=1<<a
        if min(map(pc,G))<2:continue
        union=[0]*(V+1);t=n
        for I in range(1,V+1):
            x=I&-I
            union[I]=union[I^x]|G[x.bit_length()-1]
            if not I&union[I]:t=min(t,pc(union[I])//pc(I))
        if t<2:continue
        d=max(1,t//3)
        for I in range(1,V+1):
            assert sum(min(t,pc(v&I)) for v in G)>=d*pc(I)
            flows+=1
        arrows+=1
# A concrete system of projected length-two requests. Check every subfamily and every hit.
# 2 host endpoints x 2 colors, 8 E vertices per endpoint and 8 seeds per color.
req=[(i,j) for i in range(2) for j in range(2)]
options={(i,j):[(8*i+h,16+8*j+h) for h in range(8)] for i,j in req}
covers=0
for U in range(1,16):
    wanted=[r for i,r in enumerate(req) if U>>i&1]
    # For each of the eight coordinates, hitting sets are independent and have the same cost.
    good=[X for X in range(16) if all(X>>i&1 or X>>(2+j)&1 for i,j in wanted)]
    assert 8*min(map(pc,good))>=4*len(wanted)
    table=[options[r][k] for k,r in enumerate(wanted)]
    assert len(set(sum((list(e) for e in table),[])))==2*len(wanted)
    covers+=len(good)
# Exact fixed-size conditioning probabilities and thinning / sprinkling laws.
laws=0
for n in range(3,41):
    for m in range(3,n+1):
        p=Q(m,n)
        dist=[comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)]
        assert sum(dist)==1 and max(dist)==dist[m]
        assert dist[m]*Q(m*(m-1),n*(n-1))>=Q(6,n**3)
        seed=p/4;final=p/8
        for M in [1,3,6]:
            q=p/(8*M)
            mid=1-(1-seed)*(1-q)**M*(1-final)
            extra=(p/2-mid)/(1-mid)
            assert 0<=extra<=1
            assert (1-seed)*(1-q)**M*(1-final)*(1-extra)==1-p/2
            laws+=1
print('span ranks',ranks,'short even differences',diff,'connector identities',identities,'arrow systems',arrows,'cuts',flows,'two-hop covers',covers,'exact thinning/size laws',laws)
