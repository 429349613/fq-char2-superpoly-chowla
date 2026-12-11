#!/usr/bin/env python3
"""Exact signed rough-polynomial marginal by degree, including multiplicity."""
from fractions import Fraction
from math import comb


def prime_counts(q,n):
    I=[0]*(n+1)
    for d in range(1,n+1):
        I[d]=(q**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d
    return I


def counts(q,n,z):
    I=prime_counts(q,n)
    res=[]
    for mode in ('count','mu','lambda'):
        dp=[1]+[0]*n
        for d in range(z+1,n+1):
            for v in range(n,d-1,-1):
                for k in range(1,v//d+1):
                    if mode=='mu':
                        c=(-1)**k*comb(I[d],k)
                    elif mode=='lambda':
                        c=(-1)**k*comb(I[d]+k-1,k)
                    else:
                        c=comb(I[d]+k-1,k)
                    dp[v]+=c*dp[v-k*d]
        res.append(dp[n])
    return res


def main():
    print('q n eta  scaled_mu   scaled_lambda  conditional_lambda')
    for q in (2,4):
        for eta in (Fraction(2,5),Fraction(1,4),Fraction(1,5)):
            for n in (64,128,256,512):
                z=int(eta*n)
                N,M,L=counts(q,n,z)
                assert N>0 and M<0 and L<0
                print(q,n,str(eta),f'{Fraction(n*M,q**n).__float__():.8f}',
                      f'{Fraction(n*L,q**n).__float__():.8f}',
                      f'{Fraction(L,N).__float__():.8f}')


if __name__=='__main__':
    main()

