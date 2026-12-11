"""Independent edge-copy cuts, slot payments, and stopped label exposures."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict
from math import comb
def pc(x):return bin(x).count('1')
def cuts(n):
 E=list(combinations(range(n),2))
 return [sum(1<<i for i,(a,b) in enumerate(E) if ((u>>a)^(u>>b))&1) for u in range(1,2**n-1)]
mix=classes=enc=0
for n in range(2,6):
 m=comb(n,2);C=cuts(n)
 trees=[u for u in range(2**m) if pc(u)==n-1 and all(x&u for x in C)]
 assert len(trees)==n**(n-2)
 patterns={t:[pc(x&t) for x in C] for t in trees}
 for t in trees:
  assert len({x&t for x in C})==2**(n-1)-1
  for x in C:assert sum((y&t)==(x&t) for y in C)==2
  enc+=len(C)
 for i,t in enumerate(trees):
  for u in trees[:i+1]:
   groups=defaultdict(int)
   for a,b in zip(patterns[t],patterns[u]):
    j=(a+2*b)//3
    assert j>=1 and (int(a<=2*j+2)+2*int(b<=2*j+2))*2>=3
    groups[j]+=1
   for j,v in groups.items():
    assert v<=4*sum(comb(n-1,h) for h in range(min(n-1,2*j+2)+1))
    classes+=1
   mix+=1
# Independent copies of each edge on a 3-seed triangle. J=4, x_e=2/3.
C=cuts(3);J=4;outs=loss=0
total=mgf=bad=F()
for m in product(range(J+1),repeat=3):
 prob=F(1)
 for k in m:prob*=F(comb(J,k)*2**k,3**J)
 total+=prob
 mgf+=prob*2**(m[0]+2*m[1])
 if any(sum(x for i,x in enumerate(m) if S>>i&1)<J//2 for S in C):
  bad+=prob;continue
 for h in product(*(range(v+1) for v in m)):
  masks=sum(1<<i for i,k in enumerate(h) if k)
  components=3-min(2,pc(masks))
  removed=sum(m)-sum(h)
  if components>1:assert components*J<=4*removed
  assert (components-1)*J<=4*removed
  loss+=1
 outs+=1
assert total==1 and 0<bad<1
assert mgf==(1+F(2,3))**J*(1+F(2,3)*3)**J
# Exclusive labels for two rounds. Enumerate the full hidden second law after every prefix.
# A current pair is eligible if both vertices are helpers. Use a retained flag of probability h.
p=F(1,24);f=F(1,6);h=F(1,8)
dist=[1-2*(p+f),p,f,p,f]
count=stops=0
for n in (2,3,4):
 joint=defaultdict(lambda:defaultdict(F))
 for out in product(range(5),repeat=n):
  mass=F(1)
  for i in out:mass*=dist[i]
  before=tuple(a if a<=2 else 0 for a in out)
  after=tuple(a-2 if a>2 else 0 for a in out)
  joint[before][after]+=mass
 for pre,law in joint.items():
  normal=sum(law.values());v={i for i,a in enumerate(pre) if not a}
  for mask in {2**n-1,sum(1<<i for i,x in enumerate(pre) if not x),sum((x+2)*(i+1) for i,x in enumerate(pre))%(2**n)}:
   A={i for i in range(n) if mask>>i&1}
   mom=upper=F()
   for out,pr in law.items():
    S={i for i,x in enumerate(out) if x==1};B={i for i,x in enumerate(out) if x==2}
    ps=p/(1-p-f);ph=f/(1-p-f)
    assert pr/normal==ps**len(S)*ph**len(B)*(1-ps-ph)**len(v-S-B)
    assert ps<=2*p and ph<=2*f
    stop=(1 not in pre and 2 in pre) or not S
    # For a rational base 2 per vertex, the cost of an activated pair is <= 1+2h per helper multiplicatively.
    pair=set(sorted(B)[:2]) if len(B)>1 else set()
    val=F(1) if stop else 2**len(S&A)*(1-h+h*2**len(pair&A))
    bound=2**len(S&A)*(1+2*h)**len(B&A)
    assert val<=bound
    mom+=pr*val/normal;upper+=pr*bound/normal
    stops+=stop
   assert mom<=upper==(1+ps+ph*2*h)**len(A&v)
   assert upper<=(1+2*p+4*f*h)**len(A)
   count+=1
assert count and stops
print('tree cut codes',enc,'mixtures',mix,'cut groups',classes,'retained count vectors',outs,'loss tests',loss,'prefix moments',count,'stopped terms',stops)

