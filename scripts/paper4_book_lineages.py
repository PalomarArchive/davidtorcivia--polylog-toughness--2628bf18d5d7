"""Exhaustive exploration histories on small hosts and miniature assembly."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
def subsets(S):
 for r in range(len(S)+1):
  for A in combinations(sorted(S),r):yield frozenset(A)
def neigh(G,S):return frozenset().union(*(G[v] for v in S))
def comp(G,S):
 U=set(S);R=[]
 while U:
  x={U.pop()}
  while True:
   T=neigh(G,x)&U
   if not T:break
   x.update(T);U-=T
  R.append(frozenset(x))
 return R
law=histories=traces=totalgains=0
for n in [5,6]:
 V=frozenset(range(n));ALL=list(subsets(V));p=F(1,3)
 for mode in range(4):
  G=[{v for v in V if (abs(v-i)==1 or (mode&1 and abs(v-i)==n-1) or (mode&2 and {v,i}=={1,n-2}))} for i in V]
  # A fixed tuple and a fixed realization of the past addition.
  for add in ALL:
   data=defaultdict(lambda:defaultdict(F))
   for S in ALL:
    if not {0,n-1}<=S:continue
    R=[C for C in comp(G,S|add) if {0,n-1}&C]
    if len(R)!=2:continue
    U=frozenset().union(*R)
    seen=U|neigh(G,U)
    data[(U,S&seen)][S-seen]+=p**len(S)*(1-p)**(n-len(S))
   for (U,flags),W in data.items():
    far=V-U-neigh(G,U);normal=sum(W.values())
    assert len(W)==2**len(far)
    for T in subsets(far):
     assert W[T]==normal*p**len(T)*(1-p)**(len(far)-len(T))
     law+=1
  # Every seed/addition labeling with two growth steps.
  for lab in product(range(4),repeat=n):
   S={i for i in V if lab[i]==0}
   if not S:continue
   stages=[[C for C in comp(G,{i for i in V if lab[i]<=j}) if C&S] for j in range(3)]
   for final in stages[2]:
    C=final;gains=0
    for j in [1,0]:
     pred=[X for X in stages[j] if X<=C]
     P=min(pred,key=lambda X:len(X&S))
     if len(P&S)<len(C&S):
      assert len(pred)>=2 and 2*len(P&S)<=len(C&S)
      gains+=1
     C=P
    assert 2**gains*len(C&S)<=len(final&S)
    totalgains+=gains;traces+=1
   histories+=1
# Assemble path fragments using distinct connector trees, restore unused interiors
# by base edges assigned to every connector vertex. Keep edge identities in a host set.
def chain_edges(path):return {frozenset(e) for e in zip(path,path[1:])}
assembled=used=omitted=0
for k in range(2,17):
 for reverse in [False,True]:
  # Rounds pair adjacent host paths. Each joining tree is a path, padded by unused leaves.
  sizes=[];m=k
  while m>1:sizes.append(2*m+1);m=(m+1)//2
  sizes+=[4,5]
  F=[[(i,j) for j in range(r)] for i,r in enumerate(sizes)]
  J=sum(F,[]);blocks=[[] for i in range(k)];E=set()
  for z,w in enumerate(J):
   a,b=('a',w),('b',w)
   blocks[z%k]+=[a,b]
   E|=chain_edges([a,w,b])
  for B in blocks+F:E|=chain_edges(B)
  for row in F[:-2]:
   new=[]
   for m in range(0,len(blocks)-1,2):
    X,Y=blocks[m:m+2]
    if reverse:X=X[::-1]
    link=row[2*m+1:2*m+4]
    E|=chain_edges([X[-1],link[0]])|chain_edges([link[-1],Y[0]])
    new.append(X+link+Y)
   if len(blocks)%2:new.append(blocks[-1])
   blocks=new
  assert len(blocks)==1
  for i,j,r,s in product(range(4),range(4),range(5),range(5)):
   def interval(P,i,j):
    return P[i:j+1] if i<=j else P[j:i+1][::-1]
   path=['u']+interval(F[-2],i,j)+blocks[0]+interval(F[-1],r,s)+['v']
   G=E|chain_edges(['u',F[-2][i]])|chain_edges([F[-2][j],blocks[0][0]])|chain_edges([blocks[0][-1],F[-1][r]])|chain_edges([F[-1][s],'v'])
   assert chain_edges(path)<=G
   on=set(path);out=[]
   for a,b in zip(path,path[1:]):
    out.append(a)
    if type(a)==tuple and a[0] in ['a','b'] and a[1] not in on and type(b)==tuple and a[1]==b[1]:
     out.append(a[1]);omitted+=1
   out.append('v')
   assert chain_edges(out)<=G and len(out)==len(set(out))==3*len(J)+2
   assert set(J)<=set(out) and out[0]=='u'
   used+=len(on&set(J));assembled+=1
assert min(totalgains,omitted,used)>0
print('unqueried seed laws',law,'two-step histories',histories,'backward traces',traces,'gains',totalgains,'assembled paths',assembled,'used interiors and contacts',used,'substitutions',omitted)

