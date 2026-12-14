"""Test exact CRT and phase transfer only; not an asymptotic test."""
import random
from itertools import product

def run(q,fmod,seed=20261214):
 rng=random.Random(seed+q)
 def mul(a,b):
  z=0
  while b:
   if b&1:z^=a
   b>>=1; a<<=1
   if a&q:a^=fmod
  return z
 def trim(a):
  while a and a[-1]==0:a.pop()
  return a
 def add(a,b):
  c=[0]*max(len(a),len(b))
  for k,v in enumerate(a):c[k]^=v
  for k,v in enumerate(b):c[k]^=v
  return trim(c)
 def pm(a,b):
  c=[0]*max(0,len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):c[i+j]^=mul(x,y)
  return trim(c)
 def rem(a,m):
  a=list(a); assert m[-1]==1
  while len(a)>=len(m):
   i=len(a)-len(m); f=a[-1]
   for j,x in enumerate(m):a[i+j]^=mul(f,x)
   trim(a)
  return a
 def top(a,m):
  a=rem(a,m)
  return a[-1] if len(a)==len(m)-1 else 0
 def inv(a,m):
  for u in product(range(q),repeat=len(m)-1):
   if rem(pm(a,u),m)==[1]:return trim(list(u))
  return None
 h=[0,1,1]
 cases=0
 for _ in range(6):
  # E is squarefree and coprime to h.
  a,b=rng.randrange(1,q),rng.randrange(1,q)
  while a^b^1==0:a,b=rng.randrange(1,q),rng.randrange(1,q)
  E=[a,b,1]
  h_inv=inv(h,E); E_inv=inv(E,h)
  assert h_inv and E_inv
  hE=pm(h,E)
  for _ in range(25):
   D=[rng.randrange(q),rng.randrange(q),1]
   D_inv=inv(D,E)
   if not D_inv:continue
   x,y=rng.randrange(1,q),rng.randrange(1,q)
   u=[x,x^y] # u(0)=x, u(1)=y; shift does not fix V to unit 1.
   V=rem(add(pm(pm(u,E_inv),E),pm(D_inv,h)),hE)
   eta=[rng.randrange(q) for _ in range(4)]
   assert rem(V,h)==trim(u)
   assert rem(V,E)==rem(pm(h,D_inv),E)
   assert top(pm(eta,V),hE)==(top(pm(pm(eta,u),E_inv),h)^top(pm(eta,D_inv),E))
   cases+=1
 return cases
if __name__=='__main__':
 for q,p in ((2,0x3),(4,0x7),(8,0xb),(16,0x13),(32,0x25),(64,0x43)):
  print(q,run(q,p),flush=True)
