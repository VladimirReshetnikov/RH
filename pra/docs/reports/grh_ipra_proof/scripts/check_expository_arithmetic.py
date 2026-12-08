#!/usr/bin/env python3
"""Exact finite sanity checks for the report's exposition; NOT a GRH/Lean checker."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]

def phi(n):
    return sum(gcd(a,n)==1 for a in range(1,n+1))

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def main():
    divisor_cases=0
    for m in range(1,65):
        for n in range(2,130):
            total=sum(phi(d) for d in range(1,m+1) if m%d==0 and (n-1)%d==0)
            assert total==gcd(m,n-1)
            assert 0<=total<=m
            divisor_cases+=1
    floor_cases=0
    for a in range(1,129):
        for b in range(1,129):
            k=(a.bit_length()-1)-2*(b.bit_length()-1)
            ratio=Fraction(a,b*b)
            assert Fraction(2)**(k-2)<ratio<Fraction(2)**(k+1)
            floor_cases+=1
    tail_cases=0
    for x in range(2,1025):
        terms=[]
        for p in range(2,isqrt(x)+1):
            if not prime(p): continue
            power=p*p
            while power<=x:
                terms.append((p,power));power*=p
        assert all(p<=isqrt(x) for p,_ in terms)
        assert len(terms)<=isqrt(x)*(x.bit_length()-1)
        tail_cases+=1
    budget_cases=0
    for cutoff in range(1,7):
        for level in range(5,10):
            K=2*cutoff*cutoff*level
            for r in range(1,81):
                for dim in range(r,((K+1)*r)//K+1):
                    for U in (0,1,7,29):
                        error=(r*U)//10
                        assert K*dim<=(K+1)*r
                        assert 10*error<=r*U
                        assert 9*(dim-r)*U+error<=r*U
                        budget_cases+=1
    # The common-volume and common-gain terms cancel with these literal signs.
    identity_cases=0
    for r in (1,7):
        for dim in (r,r+1):
            for H,U,t,s,vp,vm,gp,gm,eu,el in [
                (11,2,8,3,19,7,13,5,1,2),(0,0,0,0,0,0,0,0,0,0),
                (103,17,37,5,11,29,3,41,7,13)]:
                upper=(vm+r*H+r*s+r*U+2*r*gp+eu)-(vp+r*t+2*r*gm)
                lower=(vp+9*dim*U+2*r*gm+el)-(dim*H+2*r*gp+vm)
                expected=r*s+(r+9*dim)*U+eu+el-r*t-(dim-r)*H
                assert upper+lower==expected
                identity_cases+=1
    result={
        "scope":"finite exact sanity checks for the exposition; not Lean compilation, proof checking, or evidence proving GRH",
        "checks":{
            "divisor_identity_underlying_character_orthogonality":divisor_cases,
            "binary_floor_dyadic_ratio_intervals":floor_cases,
            "higher_prime_power_pair_count_bound":tail_cases,
            "terminal_rank_and_rounding_budget":budget_cases,
            "common_volume_cancellation_examples":identity_cases,
        },"result":"all assertions passed",
        "limitations":["Does not evaluate the repository's root-degree or report programs.","Does not enumerate characters or prove analytic identities.","Finite cases are illustrations, not universal proofs."]
    }
    (ROOT/'artifacts').mkdir(exist_ok=True)
    (ROOT/'artifacts/expository_arithmetic_checks.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
