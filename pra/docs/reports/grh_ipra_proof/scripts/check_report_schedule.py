#!/usr/bin/env python3
"""Exact report-schedule diagnostic; neither a GRH proof nor a report checker.

The formulas are read from OneSidedReportScaleTerms and
CountedGridResolutionTerm at RH commit 1a695e29f7581c7c845a57098698dd6c35c78c0a.
Only the clocks' small integer descriptions are calculated: no grid or D is
materialized and no analytic sample is evaluated.
"""
from math import isqrt
import json


def diagnostic():
    N = 2**80
    q = m = 7
    L = (2*N).bit_length()  # strictBinaryLength at a positive input
    guards = {
        'divisor': m % q == 0,
        'small_divisor': q <= isqrt(N),
        'wide_range': 250000*(m+1)**6 < N,
        'sieve_range': 361*(m+1)**7*L**4 < N,
    }
    assert all(guards.values())
    rows = []
    for factor, expected in [(1, (551, 92017, 4337472)), (2, (557, 93019, 4384704))]:
        y = factor*N
        h = isqrt(y-1)+1
        J = h+10+10**6*(q+20)**2*(y+h+1)**3
        H = J+8
        M = 256*(q+1)*(H+8)**2
        beta = (2*M-1).bit_length()  # ceil(log2(2M))
        gamma = (128*L-1).bit_length()
        E = beta*(13+11*gamma)
        old = 96*L*beta
        assert (beta, E, old) == expected
        rows.append({'evaluation_factor': factor, 'common_L': L, 'beta': beta,
                     'gamma': gamma, 'counted_exponent': E,
                     'earlier_harnack_exponent': old,
                     'resolution_log2': E+1})
    return {
        'repository_commit': '1a695e29f7581c7c845a57098698dd6c35c78c0a',
        'purpose': 'Exact schedule and outer-guard diagnostic only',
        'N': str(N), 'm': m, 'q': q, 'guards': guards, 'rows': rows,
        'limitations': ['No grid materialized', 'No analytic value computed',
                        'No residual cell eligibility proved', 'No report accepted',
                        'No Lean theorem compiled'],
    }


if __name__ == '__main__':
    print(json.dumps(diagnostic(), indent=2))
