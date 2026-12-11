"""Forced choices and the strict quantile witnesses. Every probability is rational."""
from itertools import combinations,product
from fractions import Fraction as F
from collections import defaultdict
from math import factorial
def mul(xs):
 a=F(1)
 for x in xs:a*=x
 return a
# Histories including a possible stop. Preserve all random choices after the forced turn.
def draw(menu,ban,force=None):
 laws=defaultdict(F)
 def rec(i,used,hist,p):
  if i==len(menu):
   laws[hist]+=p;return
  ok=[(s,q) for s,q in menu[i] if not used&s and not ban&s]
  a=sum(q for s,q in ok)
  if a<F(1,2):
   laws[hist+(0,)*(len(menu)-i)]+=p;return
  if force and force[0]==i:
   ok=[(s,F(1)) for s,q in ok if s==force[1]]
   a=1
   if not ok:laws[hist+(0,)*(len(menu)-i)]+=p;return
  for s,q in ok:rec(i+1,used|s,hist+(s,),p*q/a)
 rec(0,0,(),F(1))
 assert sum(laws.values())==1
 return laws
forced=stops=0
for shift in range(1,6):
 menu=[[(1<<((i*shift+j)%7),F(v,10)) for j,v in enumerate((1,2,3,4))] for i in range(4)]
 for ban in [0,1,2,5,8,14,19]:
  law=draw(menu,ban)
  for i,m in enumerate(menu):
   for s,q in m:
    other=draw(menu,ban,(i,s))
    for way,p in law.items():
     if way[i]==s:
      assert p<=2*q*other[way]
      forced+=1
     stops+=0 in way
assert forced and stops
# Variable w takes y[w] with probability p[w], zero otherwise. Tie handling is essential.
qt=terms=through=avoided=0
for n in range(2,9):
 for shift in range(7):
  for den in [8,128,1024,8192]:
   theta=F(1,4); ks=2
   y=[theta*F(1+(i+shift)%5,5) for i in range(n)]
   p=[F(1+((2*i+shift)%7),den) for i in range(n)]
   N=lambda t:sum(a for x,a in zip(y,p) if x>t)
   t={}
   for k in range(ks,n+1):
    u=next(z for z in sorted(set([0]+y)) if N(z)<=F(k,64))
    t[k]=max(theta/(k*k),u)
    probs=[a if x>t[k] else F() for x,a in zip(y,p)]
    assert N(t[k])==sum(probs)<=F(k,64)
    weights=[(A,2**(k+1)*mul(probs[i] for i in A)) for A in combinations(range(n),k)]
    assert sum(w for A,w in weights)<=2*(2*N(t[k]))**k/F(factorial(k))<=2*F(1,2**k)
    for i in range(n):
     v=sum(w for A,w in weights if i in A)
     assert v<=4*probs[i]*F(1,2**(k-1))
     assert probs[i]<=k*k*y[i]*p[i]/theta
     through+=1
    terms+=len(weights)
   mu=sum(a*x for a,x in zip(p,y))
   assert sum(t.values())<=2*theta+64*mu
   for W in product([0,1],repeat=n):
    values=sorted([x*w for x,w in zip(y,W)],reverse=True)
    if any(values[k-1]>u for k,u in t.items()):continue
    assert sum(values)<=(ks-1)*theta+sum(t.values())
    avoided+=1
   qt+=1
# Without extra pricing the box estimates alone can give D^2/g.
# Same marginal D-subsets drawn on g points, individual route entries 1/g on each of D*g points.
for D in (2,4,8,16,32):
 g=D*D
 x=[F(1,g)]*(g*D)
 assert sum(x)==D and sum(u*(D*u) for u in x)==F(D*D,g)
 # Whole-switch rows vs columns
 assert all(set(range(i*D,(i+1)*D))&set(range(j,D*D,D)) for i,j in product(range(D),repeat=2))
print('forced history tests',forced,'stop incidences',stops,'quantile arrays',qt,'subset terms',terms,'other-variable charges',through,'safe outcomes',avoided)

# Scaled irregular conflict lists. Discard choices with weighted degree above 1/4.
# Test all involved list subfamilies and all possible total dominators.
families=domsets=pruned=0
for n in range(2,5):
 for code in range(1<<((n*(n-1))//2)):
  vertices=[(i,z) for i in range(n) for z in range(2)]
  weights={(i,z):F(1,32) if z else F(31,32) for i,z in vertices}
  adj={v:set() for v in vertices}
  for t,(i,j) in enumerate(combinations(range(n),2)):
   v=(i,1);w=(j,int(not(code>>t&1)))
   adj[v].add(w);adj[w].add(v)
  deg={v:sum(weights[w] for w in adj[v]) for v in vertices}
  if any(sum(weights[v]*deg[v] for v in vertices if v[0]==i)>=F(1,8) for i in range(n)):continue
  good=[v for v in vertices if deg[v]<=F(1,4)]
  pruned+=len(vertices)-len(good)
  assert all(sum(weights[v] for v in good if v[0]==i)>F(1,2) for i in range(n))
  for mask in range(1,1<<len(good)):
   subset={v for k,v in enumerate(good) if mask>>k&1}
   whole=sum(all(v in subset for v in good if v[0]==i) for i in range(n))
   dominators=mask
   while dominators:
    covered=set().union(*(adj[v] for k,v in enumerate(good) if dominators>>k&1))
    if subset<=covered:
     assert bin(dominators).count('1')>=2*whole
     domsets+=1
    dominators=(dominators-1)&mask
  assert any(not any(w in adj[v] for v,w in combinations(zip(range(n),Z),2)) for Z in product(*[[z for i,z in good if i==k] for k in range(n)]))
  families+=1
assert pruned and domsets
print('filtered conflict graphs',families,'discarded choices',pruned,'total dominating sets',domsets)
