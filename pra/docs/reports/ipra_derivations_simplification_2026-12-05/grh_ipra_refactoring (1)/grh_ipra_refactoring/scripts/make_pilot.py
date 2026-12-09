#!/usr/bin/env python3
"""Generate exact-source, opt-in candidate refactors. No Lean build was run.

Usage: python make_pilot.py /path/to/RH --group basic > basic.patch
       python make_pilot.py /path/to/RH --group readback > readback.patch
       python make_pilot.py --self-test

The checkout must contain the original Git blobs. By default output a unified
patch; --apply writes only after all selected files pass the SHA/anchor checks.
"""
from __future__ import annotations
import argparse, difflib, hashlib, re, sys
from pathlib import Path

PREFIX = 'pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/'
REV = '03f1cb4ca1db4a18a1c9b70b7d5c26127a741011'

SHIFTS_OLD = '''theorem et_sh_tabPar (N q y : PTm k) :
    Syn.shift (tabPar N q y) = tabPar (Syn.shift N) (Syn.shift q) (Syn.shift y) := by
  show Syn.shift (pairT N (pairT q y)) = pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))
  simp only [shift_pairT]

theorem et_sh_regPar (N q y a b : PTm k) :
    Syn.shift (regPar N q y a b) =
      regPar (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
  show Syn.shift (pairT (pairT N (pairT q y)) (pairT a b)) =
    pairT (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))) (pairT (Syn.shift a) (Syn.shift b))
  simp only [shift_pairT]

theorem et_sh_Kt (q b : PTm k) : Syn.shift (regKt q b) = regKt (Syn.shift q) (Syn.shift b) := by
  show Syn.shift (b * q * Totient.phi q) = Syn.shift b * Syn.shift q * Totient.phi (Syn.shift q)
  simp only [Syn.shift, PTm.subst_mul, subst_ap2]

theorem et_sh_Kp (W : PTm 2) (N q y b : PTm k) :
    Syn.shift (regKp W N q y b) = regKp W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift b) := by
  show Syn.shift (b * Totient.phi q * N * inst2 W N y) =
    Syn.shift b * Totient.phi (Syn.shift q) * Syn.shift N * inst2 W (Syn.shift N) (Syn.shift y)
  simp only [Syn.shift, PTm.subst_mul, subst_ap2, subst_inst2]

theorem et_sh_Km (W : PTm 2) (N q y a b : PTm k) :
    Syn.shift (regKm W N q y a b) =
      regKm W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
  show Syn.shift (q * monus (two * b) a * ap2 (sumF (tabB W)) q (pairT N (pairT q y))) =
    Syn.shift q * monus (two * Syn.shift b) (Syn.shift a) *
      ap2 (sumF (tabB W)) (Syn.shift q) (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y)))
  simp only [Syn.shift, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
'''
SHIFTS_NEW = '''theorem et_sh_tabPar (N q y : PTm k) :
    Syn.shift (tabPar N q y) = tabPar (Syn.shift N) (Syn.shift q) (Syn.shift y) := by
  simp only [tabPar, shift_pairT]

theorem et_sh_regPar (N q y a b : PTm k) :
    Syn.shift (regPar N q y a b) =
      regPar (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
  simp only [regPar, shift_pairT]

theorem et_sh_Kt (q b : PTm k) : Syn.shift (regKt q b) = regKt (Syn.shift q) (Syn.shift b) := by
  simp only [regKt, Syn.shift, PTm.subst_mul, subst_ap2]

theorem et_sh_Kp (W : PTm 2) (N q y b : PTm k) :
    Syn.shift (regKp W N q y b) = regKp W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift b) := by
  simp only [regKp, Syn.shift, PTm.subst_mul, subst_ap2, subst_inst2]

theorem et_sh_Km (W : PTm 2) (N q y a b : PTm k) :
    Syn.shift (regKm W N q y a b) =
      regKm W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
  simp only [regKm, Syn.shift, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
'''
ENDPOINT_OLD = '''private theorem transfer_report_inputs
    (old new : {k : ℕ} → PTm k → PTm k → Fm PTm k)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ new reportCutoff (var 0)))
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] new N q) → (Θ ⊢[PRAAx] old N q)) :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ old reportCutoff (var 0)) := by
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  exact reduce N q (shifted_report_modulus hd hs).andE₂.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)

private theorem grh_of_report_inputs
    (test : {n : ℕ} → PTm n → PTm n → Fm PTm n)
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
      (Θ ⊢[PRAAx] test N q) → (Θ ⊢[PRAAx] acceptedReports N q))
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ test reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_shifted_report_certificates
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have geometry := shifted_report_modulus hd hs
  exact reduce N q geometry.andE₂.andE₁ geometry.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)
'''
ENDPOINT_NEW = '''private theorem transfer_report_inputs
    (old new : {k : ℕ} → PTm k → PTm k → Fm PTm k)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ new reportCutoff (var 0)))
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
      (Θ ⊢[PRAAx] new N q) → (Θ ⊢[PRAAx] old N q)) :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ old reportCutoff (var 0)) := by
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have geometry := shifted_report_modulus hd hs
  exact reduce N q geometry.andE₂.andE₁ geometry.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)

private theorem grh_of_report_inputs
    (test : {n : ℕ} → PTm n → PTm n → Fm PTm n)
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
      (Θ ⊢[PRAAx] test N q) → (Θ ⊢[PRAAx] acceptedReports N q))
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ test reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_shifted_report_certificates (transfer_report_inputs (@acceptedReports) test h reduce)
'''
TRANSFER_CALLS = [
 ('remainingReportInputsStrictLeft','remainingReportInputsAtFrontier'),
 ('remainingReportInputsAtFrontier','remainingReportInputsOutsideLocalAxis'),
 ('remainingReportInputsOutsideLocalAxis','remainingReportInputsOutsideLowBand'),
 ('remainingReportInputsOutsideFixedBands','remainingReportInputsOutsideFourUnitBand'),
 ('remainingReportInputsOutsideFourUnitBand','remainingReportInputsOutsideFourUnitBands'),
]
READBACK_OLD = '''private theorem capped_at (p w J y I : PTm n) :
    Γ ⊢[PRAAx] inst2 (cappedBody G) I (data p w J y) ≐ capped G p w J y I := by
  have read : inst2 (cappedBody G) I (data p w J y) =
      capped G (fstT (data p w J y)) (fstT (sndT (data p w J y))) (fstT (sndT (sndT (data p w J y))))
        (sndT (sndT (sndT (data p w J y)))) I := by
    rw [cappedBody, inst2, subst_capped]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have t1 := snd_pair (Γ := Γ) p (pairT w (pairT J y))
  have t2 := t1.sndE
  unfold data
  ipra_congr (capped G (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair p (pairT w (pairT J y)), t1.fstE, t2.fstE, t2.sndE, .eqRefl I] using [subst_capped]

private theorem increment_at (p w J y I : PTm n) :
    Γ ⊢[PRAAx] inst2 (incrementBody G) I (data p w J y) ≐ increment G p w J y I := by
  have read : inst2 (incrementBody G) I (data p w J y) =
      increment G (fstT (data p w J y)) (fstT (sndT (data p w J y))) (fstT (sndT (sndT (data p w J y))))
        (sndT (sndT (sndT (data p w J y)))) I := by
    rw [incrementBody, inst2, subst_increment]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have t1 := snd_pair (Γ := Γ) p (pairT w (pairT J y))
  have t2 := t1.sndE
  unfold data
  ipra_congr (increment G (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair p (pairT w (pairT J y)), t1.fstE, t2.fstE, t2.sndE, .eqRefl I] using [subst_increment]

theorem shortened_at (p w y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (shortenedBody G) j (pairT p (pairT w y)) ≐ shortened G p w y j := by
  have read : inst2 (shortenedBody G) j (pairT p (pairT w y)) =
      shortened G (fstT (pairT p (pairT w y))) (fstT (sndT (pairT p (pairT w y)))) (sndT (sndT (pairT p (pairT w y))))
        j := by
    rw [shortenedBody, inst2, subst_shortened]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have t1 := snd_pair (Γ := Γ) p (pairT w y)
  ipra_congr (shortened G (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w y), t1.fstE, t1.sndE, .eqRefl j] using [subst_shortened]
'''
READBACK_NEW = '''private theorem capped_at (p w J y I : PTm n) :
    Γ ⊢[PRAAx] inst2 (cappedBody G) I (data p w J y) ≐ capped G p w J y I := by
  simpa [cappedBody, inst2, data, pairVector, pairVectorField, subst_capped] using
    (subst_pairVector_eq (Γ := Γ) (k := 3)
      (capped G (var 1) (var 2) (var 3) (var 4) (var 0) : PTm 5) I ![p, w, J, y])

private theorem increment_at (p w J y I : PTm n) :
    Γ ⊢[PRAAx] inst2 (incrementBody G) I (data p w J y) ≐ increment G p w J y I := by
  simpa [incrementBody, inst2, data, pairVector, pairVectorField, subst_increment] using
    (subst_pairVector_eq (Γ := Γ) (k := 3)
      (increment G (var 1) (var 2) (var 3) (var 4) (var 0) : PTm 5) I ![p, w, J, y])

theorem shortened_at (p w y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (shortenedBody G) j (pairT p (pairT w y)) ≐ shortened G p w y j := by
  simpa [shortenedBody, inst2, pairVector, pairVectorField, subst_shortened] using
    (subst_pairVector_eq (Γ := Γ) (k := 2)
      (shortened G (var 1) (var 2) (var 3) (var 0) : PTm 4) j ![p, w, y])
'''

def endpoint_edits():
    pairs = [(ENDPOINT_OLD, ENDPOINT_NEW)]
    for old,new in TRANSFER_CALLS:
        p = f'  apply transfer_report_inputs (@{old}) (@{new}) h\n  intro k Θ N q hq '
        pairs.append((p+'data\n',p+'_hN data\n'))
    return pairs

FILES = {
 'basic': [
    ('Evaluators/Shared/EvaluatorTable.lean','2a0ecfdc08e86e59980a9d3a86d531fe993b3bfe',[(SHIFTS_OLD,SHIFTS_NEW)]),
    ('Primes/Progressions/RetainedCharacterPerronGRHEndpoint.lean','6d3c4d7eb4cec6fce008b4c94272526e55326ce1',endpoint_edits())],
 'readback': [('Completion/SourceCoefficientReductionUniqueColumnSums.lean','d001e1eadb650ed8841fb01000aaa5fa66f211a8',[(READBACK_OLD,READBACK_NEW)])],
}

def git_blob_sha(b: bytes) -> str:
    return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()

def edit(s, pairs):
    for old,new in pairs:
        if s.count(old)!=1:
            raise ValueError(f'Expected one exact occurrence, got {s.count(old)}: {old[:100]!r}')
        s=s.replace(old,new,1)
    return s

def selected(group):
    return sum((FILES[x] for x in (FILES if group=='all' else [group])),[])

def self_test():
    for path,_,pairs in selected('all'):
        # Exact excerpts retrieved from connector, not entire source files.
        fixture='\n\n'.join(old for old,_ in pairs)
        changed=edit(fixture,pairs)
        assert changed=='\n\n'.join(new for _,new in pairs)
        try: edit(changed,pairs)
        except ValueError: pass
        else: raise AssertionError('unexpected repeat edit')
        print(f'{path}: {sum(len(o.splitlines()) for o,n in pairs)} -> '
              f'{sum(len(n.splitlines()) for o,n in pairs)} matched-block lines')
    assert git_blob_sha(b'')=='e69de29bb2d1d6434b8b29ae775ad8c2e48c5391'
    print('Text-transform self-test passed; Lean elaboration NOT tested.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo',nargs='?',type=Path)
    p.add_argument('--group',choices=['basic','readback','all'],default='basic')
    p.add_argument('--apply',action='store_true')
    p.add_argument('--self-test',action='store_true')
    args=p.parse_args()
    if args.self_test: self_test(); return
    if args.repo is None: p.error('supply a repository checkout or --self-test')
    results=[]
    for path,sha,pairs in selected(args.group):
        rel=PREFIX+path; f=args.repo/rel; raw=f.read_bytes()
        if git_blob_sha(raw)!=sha:
            raise SystemExit(f'{rel}: wrong blob (expected {sha}); use revision {REV} and clean files')
        old=raw.decode('utf-8'); new=edit(old,pairs); results.append((rel,f,old,new))
    for rel,f,old,new in results:
        if args.apply:
            f.write_bytes(new.encode('utf-8'))
        else:
            sys.stdout.writelines(difflib.unified_diff(old.splitlines(True),new.splitlines(True),
                                            'a/'+rel,'b/'+rel))
        print(f'{rel}: {len(old.splitlines())} -> {len(new.splitlines())} lines',file=sys.stderr)

if __name__=='__main__': main()
