"""Boundary routings, replacing by cliques, small separations and edge contraction."""
from functools import lru_cache
from itertools import combinations,product
def pc(x):return bin(x).count('1')
def bits(x):
 while x:
  b=x&-x
  yield b
  x^=b
def sub(x):
 t=x
 while True:
  yield t
  if not t:break
  t=(t-1)&x
@lru_cache(None)
def match(X):
 if not X:return ((),)
 x=X&-X
 return match(X^x)+tuple(((x,y),)+M for y in bits(X^x) for M in match(X^x^y))
def solve(E,X,V):
 def route(x,y,F):
  if x|y in E:
   yield 0
   return
  for u in bits(F):
   if x|u in E:
    for p in route(u,y,F^u):yield p|u
 def pack(M,R):
  if not M:return True
  x,y=M[0]
  return any(pack(M[1:],R^p) for p in route(x,y,R))
 return {M for M in match(X) if pack(M,V^X)}
con=rig=dense=gap=eligible=0
for n in [4,5]:
 V=(1<<n)-1;X=7 if n==5 else 3
 pairs=[u|v for u,v in combinations(bits(V),2)]
 for code in range(1<<len(pairs)):
  E={e for i,e in enumerate(pairs) if code>>i&1}
  ans=solve(E,X,V)
  def sep(T):
   return all(not e&T or not e&(V^T) for e in E if not e&X)
  for e in E:
   if e&X:continue
   a,b=bits(e)
   Z={((h^b)|a if h&b else h) for h in E-{e}}
   assert solve(Z,X,V^b)<=ans
   common=sum((a|z in E and b|z in E) for z in bits(V^e))
   assert len(E)-len(Z)==common+1
   assert sum(bool(h&~X) for h in E)-sum(bool(h&~X) for h in Z)==common+1
   con+=1
  # Any nonempty far interior U outside X, boundary S including its entire outside neighborhood.
  sides=[]
  for U in sub(V^X):
   if not U:continue
   for S in sub(V^U):
    if any(h&U and h&(V^U^S) for h in E):continue
    m=sum(bool(h&U) for h in E)
    sides.append((U,S,m))
    if len(solve(E,S,U|S))==len(match(S)):
     E2={h for h in E if not h&U}|{h for h in pairs if h&S==h}
     assert solve(E2,X,V^U)==ans
     rig+=1
  # For every violating smaller far side of minimum order, check nested eligibility.
  for lam in [1,2,3]:
   bad=[(pc(U|S),U,S) for U,S,m in sides if pc(S)<pc(X) and m>lam*pc(U)]
   if bad:
    k,U,S=min(bad)
    assert all(m<=lam*pc(W) for W,T,m in sides if W&U==W and T&(U|S)==T and pc(T)<pc(S))
    dense+=1
   elif sum(bool(h&~X) for h in E)>lam*pc(V^X):
    eligible+=1
   if not bad:
    for e in E:
     if e&X:continue
     a,b=bits(e)
     common=sum((a|z in E and b|z in E) for z in bits(V^e))
     if common<pc(X):continue
     for U in sub(V^X):
      if pc(U&e)!=1:continue
      N=0
      for f in E-{e}:
       if f&U:N|=f
      assert pc(N&~U)>=pc(X)
      gap+=1
# 4-terminal matchings with larger boundaries, including overlapping target and root sets.
four=0
n=6;V=63;X=15
pairs=[u|v for u,v in combinations(bits(V),2)]
for code in range(0,1<<15,7):
 E={h for i,h in enumerate(pairs) if code>>i&1}
 ans=solve(E,X,V)
 if 48 in E:
  Z={(h^32)|16 if h&32 else h for h in E-{48}}
  assert solve(Z,X,31)<=ans
  four+=1
 assert len(match(15))==10
assert min(con,rig,dense,gap,eligible,four)>0
print('contractions',con,'four-terminal lifts',four,'clique replacements',rig,'minimum dense sides',dense,'small cuts excluded',gap,'scaled eligible pairs',eligible)

