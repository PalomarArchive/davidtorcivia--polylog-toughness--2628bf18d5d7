# Adapted from the supplied paper4_upgrade_stitch.py fixtures.
# Inherited finite fixtures from the supplied Cannonball 1 verification suite.
"""Two subdivided trees extended before parity correction. Parallel identities matter."""
from itertools import product,combinations
from collections import defaultdict
def spanning(edges,n):
    assert len(edges)==n-1
    seen={0}
    for _ in range(n):
        for u,v in edges:
            if u in seen or v in seen:seen.update((u,v))
    assert len(seen)==n
def construct(m,depth,shift,u,v,empty=False):
    # m contracted cliques, then interiors of two trees, ordinary exterior chain and two protected exterior leaves
    W=[list(range(m,2*m-1)),list(range(2*m-1,3*m-2))]
    start=3*m-2
    n=start+depth+2
    if empty:
        assert depth==0
        T=[[(k,k+1) for k in range(m-1)],[(0,k+1) for k in range(m-1)]]
        n=m
        W=[[],[]]
    else:T=[[],[]]
    for j in (0,1):
        for k,w in enumerate(W[j]):
            a,b=(k,k+1) if j==0 else (0,k+1)
            T[j].extend([(a,w),(w,b)])
    for j in (0,1):
        for w in W[1-j]:T[j].append((w,(w+shift)%m))
        for w in range(start,n):
            # disjoint incoming heads, descending to a bag, avoiding either terminal
            if j==0 and w>start and w-1 not in (u,v) and w-1<start+depth:
                T[j].append((w,w-1))
            else:T[j].append((w,(w+shift+2*j)%m))
        spanning(T[j],n)
    counts=[sum(x in e for A in T for e in A) for x in range(m,n)]
    assert not counts or (max(counts)<=3 and min(counts)>=2)
    assert all(counts[x-m]==2 for x in (u,v) if x>=m)
    ports=defaultdict(list)
    external=set()
    identity={}
    def endpoint(x,i):
        if x>=m:return (x,0)
        P=(x,i+1)
        ports[x].append(P)
        return P
    for i,(a,b) in enumerate(T[0]+T[1]):
        P,Q=endpoint(a,2*i),endpoint(b,2*i+1)
        identity[i,a]=P
        identity[i,b]=Q
        external.add(frozenset((P,Q)))
    assert len(external)==2*(n-1)
    left=(u,-1 if u<m else 0);right=(v,-2 if v<m else 0)
    if u<m:ports[u].append(left)
    if v<m:ports[v].append(right)
    for i in range(m):
        assert len(ports[i])<=50
        ports[i]+=[(i,-j-3) for j in range(50-len(ports[i]))]
        assert len(ports[i])==50
    allV=set(sum(ports.values(),[]))|{(x,0) for x in range(m,n)}
    def parity(edges):
        odd=set()
        for a,b in edges:odd^={a,b}
        return odd
    target={u}^{v}
    desired=target^parity(T[0])
    A=defaultdict(list)
    for i,(a,b) in enumerate(T[1],n-1):A[a].append((b,i));A[b].append((a,i))
    ids=set(range(n-1))
    def rec(x,p):
        o=x in desired
        for y,i in A[x]:
            if y==p:continue
            if rec(y,x):
                ids.add(i);o=not o
        return o
    assert not rec(0,-1)
    full=T[0]+T[1]
    assert parity([full[i] for i in ids])==target
    E=defaultdict(list)
    for i in ids:
        a,b=full[i]
        E[a].append((b,i));E[b].append((a,i))
    stack=[(u,-1)];rev=[];used=set()
    while stack:
        x=stack[-1][0]
        while E[x] and E[x][-1][1] in used:E[x].pop()
        if not E[x]:rev.append(stack.pop());continue
        y,i=E[x].pop()
        stack.append((y,i));used.add(i)
    walk=rev[::-1]
    assert used==ids and walk[-1][0]==v and walk[0][0]==u
    path=[];done=set()
    for j,(x,i) in enumerate(walk):
        p=identity[i,x] if j else left
        q=identity[walk[j+1][1],x] if j+1<len(walk) else right
        if x>=m:
            assert p==q
            path.append(p);continue
        assert p!=q
        extra=[]
        if x not in done:
            extra=[z for z in ports[x] if z not in (left,right) and (z[1]<0 or (z[1]-1)//2 not in ids)]
        done.add(x)
        path.extend([p]+extra+[q])
    assert path[0]==left and path[-1]==right and set(path)==allV and len(path)==len(allV)
    assert all((p[0]==q[0]<m) or frozenset((p,q)) in external for p,q in zip(path,path[1:]))
    return len(path),len(ids)<2*n-2
count=total=skips=0
for m,depth in product(range(1,9),[0,1,5,10]):
    n=3*m-2+depth+2
    ends=list(range(m))+[n-2,n-1]
    for a,b in product(ends,repeat=2):
        if a==b>=m:continue
        for shift in range(3):
            used,skip=construct(m,depth,shift,a,b)
            count+=1;total+=used;skips+=skip
for b in range(1,5001):
    d=8 if b==1 else 4*b+6
    k=8*b+4
    assert 4*2*k<=16*(k-1)
    assert 40*k<64*(k-1)
    assert k-2-(2*b+1)>=k//2
    assert 6*d-((6*d+9)//8)>=5*d
print('physical lifts',count,'vertices covered',total,'proper parity subsets',skips,'slot scales',5000)

blank=0
for m in range(1,12):
    for a,b in product(range(m),repeat=2):
        size,skip=construct(m,0,0,a,b,True)
        assert size==50*m
        blank+=1
print('empty exterior lifts',blank,'including zero-edge single bag; all bags exactly 50')
