"""Exact finite verification of the ratio comparison, including empty layers."""
from fractions import Fraction as F
from itertools import product

def check():
    cases = 0
    for d in range(5):
        for a,b,r,s,m in product(range(-d,d+1),range(-3,4),range(5),range(1,10),range(1,5)):
            b=F(b,3)
            x=F(a,d) if d else 0
            s=F(s,9)
            y=m*r
            assert s*abs(x-b)<=abs(a-b*y)+abs(d-y)+2*abs(s-r)
            assert (x-b)**2<=972*((a-b*y)**2+(d-y)**2+(s-r)**2)
            cases+=1
    print("Exact ratio checks:",cases)
if __name__=="__main__":
    check()
