"""Integer and rational certificates for both thresholds and the auxiliary constants."""
from fractions import Fraction as Q
from math import comb
def c(x):return (x-1).bit_length()
def pow2(e):return Q(1<<e) if e>=0 else Q(1,1<<(-e))
h=pow2
def lnupper(v):return c(v)*Q(3,4)
def lnlo(v):return (v.bit_length()-1)*Q(2,3)
assert Q(2,3)/201**2>=h(-16)
assert Q(31,32)**2>Q(1,2)
assert Q(1,4)+Q(1,2)>0 and Q(1,4)+Q(1,3)<1
assert Q(1,7)+Q(1,128)<Q(1,2)
assert Q(1,600)-Q(3,4096)-Q(2,2**32)>Q(1,2048)
assert 256*Q(2,3)/128>1
assert Q(2,3)/128-Q(4,2**14)>Q(1,256)
assert 2048>=8*256 and Q(8,32)<=1
assert 3*23>64 and 2*23-32>=3 and Q(3,4)**2*(1-h(-16))>=Q(1,2)
assert Q(1,4)**2*(1-h(-16))>=h(-5)
assert 288*1024<=2**40 and 32*2048==2**16
assert Q(31,32)**16>=Q(1,2)
assert 4*128*2**10*2**15<=2**36
assert 32*2**21<=2**36
assert 2*Q(1,64)+4*Q(1,64)<Q(1,8)
assert 16*(h(-10)+h(-40))<Q(1,8) and h(-4)+h(-20)+h(-10)<Q(1,2)
assert 16*h(-20)+h(-6)<Q(1,8)
assert Q(4,5)+Q(3,22)<1 and Q(8*12,11*64)==Q(3,22)
for b in range(2,17):
 assert Q(2,3)/(64*b)-3*h(-22)*Q(256,b)>=Q(1,128*b)
 assert Q(2,3)/16-3*h(-22)*b>=Q(1,128*b)
 assert (Q(128,3)/(16*b*12**b)-2**64*3*h(-184)*128)*2**12*12**(b-2)>=4
 assert Q(2**12*12**(b-2),16*b*12**b)>=Q(1,9)
def audit(L,alt):
 A=1+c(L)
 assert 3<=A<=L and lnupper(L)<=A and lnupper(A)<=A
 D=2**(48 if alt else 20)*L*A
 H=2**50*A**2
 g=2**400*L*A**10 if alt else 2**220*L*D*A**4
 K=2**64*A*g if alt else 256*g
 T=2**240*L*D**3*A*g if alt else 2**220*L*D**3*g
 assert T==(2**784*L**5*A**14 if alt else 2**520*L**6*A**8)
 d=D//16
 U=g*D**5
 assert lnupper(16*U)<=200*A
 assert 4*D<g//16 and 2*Q(1,D**2)<Q(2,3*256*L)
 assert Q(d//4-1,512*L)>A+2 and 2*d+2*L+1<D
 assert (2**36*A**2-2)*h(-25)/A>200*A
 assert (32*2**36*A*A+1)*16<H
 assert 2*200*A*2+3<2**11*A and 4*2**11*A*4<H
 assert 7*g//8>g//2 and 2**5*g>=32*g
 assert 33*g*64<(64-3)*K
 eta=h(-80)/L
 if not alt:
  assert lnupper(D)<=7*A
  assert Q(8*D*H**2,g)<=eta
 else:
  e=h(-30)/A
  assert 2*e+h(-23)/A<=h(-22)/A
  assert Q(2,D)<h(-25)/A and (1-h(-25)/A)*h(-23)/A>2*h(-25)/A
  assert (33*g+2**26*A*(2*g+1))*64<(64-3)*K
  assert 3*2**60*A*g<K and (2**60*A*g-2*e*g)*h(-25)/A/2>2*256*g
  assert 10*D<=e*g/8 and 3*Q(1,D)<Q(2,3*256*L)
  assert g*D**3+2<=2*g*D**3 and 2*g*D**4+10*D<U
  assert (2**42*A*A-1)*e/4>200*A
  assert 2**42*A**2<=d//4 and 6*d+2*L+2<D
  hp=2**84*A**3;M=2**150*A**5
  assert 32*2**42*A**2/e+1<hp
  assert 2+2**40*A**2*(16+hp)<M
  assert Q(4*M*M,g)<=eta
  theta=h(-40)/A; ks=2**16*A
  assert Q(8*D*hp**2,g)<=theta
  assert (ks+2)*theta+64*h(-19)<h(-10)
  assert c(D)<=18*A and c(2**40*A)<=15*A
  assert 11+4*18*A+15*A+4-ks//2< -6
  assert 2*Q(1,2**14)<Q(1,129)
 t=T//2**42
 R=2**14*L;J=2**18*L;f=Q(1,4*R);p=h(-80)/(L*D**3)
 s=h(-26)*t if alt else f*f*t/1024
 k0=2**18*K;marks=2**40*K;rho=h(-50)/D**3
 assert p*t==(2**118*A*g if alt else 2**98*g)
 assert p*s==(2**92*A*g if alt else Q(2**56*g,L**2))
 assert p*t/2>=2*marks and 1+4/p<=2*s and s>=2**14
 assert p*t>=256*L and s>=2**32*L and t>R and t>D
 assert R*(p+f)<Q(1,2) and p<=f
 if alt:
  assert R*(4*p+2*J/s)<=rho and s>=2**65*R*J*L*L
  assert 32*R*J/s<=(h(-30)/L)**2 and 2*R*p<=Q(1,2)
 else:
  assert 8*f*J/s<=p and 3*R*p<=rho and 2*J<=s
 assert (35*D**3*rho-h(-22))/(2*eta)<-300*L
 assert (h(-19)+eta-h(-11))/eta<-200*L
 assert Q(2*K+2*2049*K,marks)+2*2049*Q(k0,marks)*Q(17,16)+2*Q(K,k0)<Q(1,4)
 assert R-L-2>=8192*L and 8192>4098
 assert J//8>100*L and J//256>=100*L
 z=2**32*L
 assert Q(1,129)-Q(1,z)>0 and Q(1,128)-Q(1,129)>Q(1,z)
 assert Q(1,4*129)-Q(2*L,z)>Q(1,540) and Q(1,256)-Q(L,z)>Q(1,300)
 assert z*(Q(1,540)-Q(1,600))>1
 for b,m,a,sb in [(160,28,31,70),(660,196,199,430)]:
  t=2**b*L*A;r=256*L+2;m1=t>>m
  assert m1>=t>> (m+1) and r<=512*L
  assert Q(m1,16*r)>lnupper(4*(t*t*r+1)) and m1>32*r
  assert 4*r*t<=m1*2**a*r and 1+2**a*r<=2*(t>>sb) and (t>>sb)>=8*r
  assert (t>>(26 if b==160 else 193))>=4*2**a*r
  if b==160:
   assert lnupper(4*(t*t*r+1))<400*A
   assert 16*6*h(-22)*t<t//8-t//16
   assert (t>>45)>=2**32*L and r*8<t
  else:assert (t>>399)>=2**32*L
sizes=set(range(4,4097))|{2**j+i for j in range(2,301) for i in [-1,0,1] if 4<=2**j+i<=2**300}
for L in sorted(sizes):
 for alt in (False,True):audit(L,alt)
for n in range(3,100001):
 L=2+c(n)
 assert 2**(L-3)<n<=2**(L-2) and n<=2**L and 6*(n+1)*n*(n-1)<=6*n**3
 assert 2*n*4<2**(2*L)
print('exact parameter grid',len(sizes),'per architecture; largest L = 2^300; orders',99998,'list sizes',15)

