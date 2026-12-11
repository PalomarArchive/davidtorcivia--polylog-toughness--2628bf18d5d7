"""Exact rank-price, growth, entropy and small-set removal checks."""
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache
from math import comb
# Enclose logarithms by an atanh series at a mantissa between 1 and 2.
def series(x):
 t=(x-1)/(x+1);s=F();u=t
 for i in range(12):
  s+=2*u/(2*i+1);u*=t*t
 return s,s+2*u/((2*i+3)*(1-t*t))
low,hi=series(F(2))
assert F(2,3)<low<hi<F(3,4)
@lru_cache(None)
def pot(x):
 k=x.bit_length()-1
 u,v=series(F(x,2**k))
 f=lambda z:2+z/11-5/(5+z)
 return f(u+k*low),f(v+k*hi)
splits=0
for g in [1,2,4,6]:
 for v in range(32*g+1,257):
  w=v-g
  for a in range(1,1+v//2):
   sep=a*(pot(v)[1]-pot(a)[0])/64
   assert pot(w)[0]-pot(a)[1]>=(pot(v)[1]-pot(a)[0])/2
   assert a*pot(a)[1]+4*sep<=a*pot(w)[0]
   assert a*(pot(v)[1]-pot(a)[0])<=v*pot(v)[0]-a*pot(a)[1]-(v-a)*pot(v-a)[1]
   assert (pot(v)[0]-pot(a)[1])>=F(1,2**16*5)
   assert (a+int(sep))*pot(a+int(sep))[1]+(w-a)*pot(w-a)[1] <= w*pot(w)[0]
   splits+=1
# Rescaled two cutoffs. Enumerate all orderings up to ties via integer prices.
# Each path is reconstructed from first entries, also with the cheaper list activated mid-search.
runs=late=meeting=0
for n in [8,10,14]:
 for rad in (2,3,4):
  G=[{j for j in range(n) if 0<min((i-j)%n,(j-i)%n)<=rad} for i in range(n)]
  for P in combinations(range(n),3):
   y=[1]*n
   for i,v in enumerate(P):y[v]=10-2*i
   for a,b in [(0,n//2),(1,n-2)]:
    z=y.copy();z[a]=z[b]=0
    order=sorted(range(n),key=lambda i:-z[i])
    def ball(s):
     path={s:[s]};cost={s:(0,0)}
     for _ in range(n):
      if len(path)>n//2:break
      big=len(path)>=4
      ban=set(order[:3 if big else 1])-{a,b}
      prev=path.copy()
      for u in prev:
       for v in sorted(G[u]-ban):
        if v not in path:
         path[v]=path[u]+[v]
         e,f=cost[u];cost[v]=e+(not big),f+big
         assert len(set(path[v]))==len(path[v])
         assert sum(z[i] for i in path[v])<=cost[v][0]*F(sum(sorted(z,reverse=True)[:2]),2)+cost[v][1]*F(sum(z),3)
         assert z[v]<=F(sum(z[i] for i in order[:3]),3) if big else z[v]<=max(z)
      if len(path)==len(prev):break
     return path,cost
    left,l=ball(a);right,r=ball(b)
    if min(len(left),len(right))>n//2:
     m=min(left.keys()&right.keys(),key=lambda x:len(left[x])+len(right[x]))
     path=left[m]+right[m][-2::-1]
     assert path[0]==a and path[-1]==b and len(set(path))==len(path)
     assert all(j in G[i] for i,j in zip(path,path[1:]))
     meeting+=1
    late+=any(v[1] for v in l.values())
    runs+=1
assert late and meeting
# Convex price set, all capped vertices vs. support function. Check the induced products.
boxes=0
for g in range(1,6):
 vertices=[tuple(F(int(i in C),g) for i in range(5)) for k in range(g+1) for C in combinations(range(5),k)]
 for y in product(range(3),repeat=5):
  assert max(sum(i*j for i,j in zip(y,z)) for z in vertices)==F(sum(sorted(y,reverse=True)[:g]),g)
  boxes+=1
 for z in vertices:
  for t in vertices:
   D=3
   x=[a+F(1,g*D**2) for a in z];y=[a+F(1,g*D**2) for a in t]
   assert sum(a*b for a,b in zip(x,y))<=F(4,g)
# Witness union, all actual peel orders with scaled g and arbitrary initial deletion.
# Test the combinatorial inequalities independently of existence of expansion.
peels=steps=0
V=set(range(6));g=2;eps=F(1,3)
def subs(S):
 for k in range(1,min(len(S),4)+1):
  for C in combinations(sorted(S),k):yield set(C)
for deg in [1,2,3]:
 for skip in range(5):
  G=[{j for j in V if j!=i and (min((i-j)%6,(j-i)%6)<=deg or (i+j)%6==skip)} for i in V]
  def out(S):return set().union(*(G[v] for v in S))-S
  def rec(W,B,small,big):
   global steps,peels
   assert len(out(big))<=len(B)+len(small)+2*eps*len(big)
   assert W|small|big|B==V
   if small|big:peels+=1
   for X in subs(W):
    boundary=out(X)&W
    if len(boundary)>=eps*(g+len(X)):continue
    if len(X)<g:
     for v in X:
      assert len(G[v]&W)<2*g
      assert len(G[v]&(V-(W-X)))>=len(G[v])-2*eps*g
     rec(W-X,B,small|X,big)
    else:rec(W-X,B,small,big|X)
    steps+=1
  for B in subs(V):rec(V-B,B,set(),set())
assert peels and steps
print('rational log split enclosures',splits,'two-cutoff searches',runs,'late phases',late,'meeting paths',meeting,'price boxes',boxes,'removal prefixes',peels)

