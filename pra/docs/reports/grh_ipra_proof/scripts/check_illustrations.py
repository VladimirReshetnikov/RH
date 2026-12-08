#!/usr/bin/env python3
"""Check arithmetic illustrations in the report, independently of Lean.

These checks neither evaluate the repository's compiled terms nor replace
the uniform theorems described in the report.
"""
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

result = {'scope':'Expository arithmetic only; not Lean verification or GRH computation.'}
digits=[0,1,2]
raw=sum(d*3**i for i,d in enumerate(digits))
assert raw==21 and raw<3**3
assert [(raw//3**i)%3 for i in range(3)]==digits
result['modulus_three_character_code']={'digits':digits,'radix':3,'code':raw,'bound':27}

quarter_cases=0
for D in range(1,257):
    k=2+D.bit_length()
    assert 4*D<=2**k
    assert Fraction(1,D)-Fraction(1,4*D)-Fraction(1,4*D)==Fraction(1,2*D)
    quarter_cases+=1
result['quarter_margin_cases']=quarter_cases

terminal_cases=0
for r in range(1,41):
    for v in range(r,11*r//10+1):
        for H in [0,1,7,101]:
            for U in [0,1,5,10,47]:
                for e in sorted({0,r*U//10}):
                    A=r*H+r*U+9*v*U+e
                    B=v*H+11*r*U
                    slack=10*(v-r)*H+9*(11*r-10*v)*U+(r*U-10*e)
                    assert 10*B-10*A==slack>=0
                    terminal_cases+=1
result['terminal_reserve_cases']=terminal_cases
result['terminal_reserve_identity']='10(B-A)=10(v-r)H+9(11r-10v)U+(rU-10e)'

window_cases=0
for A in range(1,257):
    a=A.bit_length()-1
    for k in range(13):
        for budget in range(101):
            T=isqrt(budget)
            left=(a-k)**2<=budget
            right=2**max(k-T,0)<=A<2**(k+T+1)
            assert left==right,(A,k,budget)
            window_cases+=1
result['exact_floor_window_cases']=window_cases
result['harmonic_allowance']=39467+6033
assert result['harmonic_allowance']==45500
result['status']='all illustration checks passed'
path=Path(__file__).resolve().parents[1]/'artifacts/illustration_checks.json'
path.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
