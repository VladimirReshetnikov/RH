import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovNear

/-! Propagate a congruence from one column to the next. An integral
local operator U and the scaled value W need commute only to the
precision being tested. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open SpreadCodedMatrixAlgebra (matSub_congr same_refl rightMap_sub_left rightMap_sub_right)
open SpreadCodedPAdicIntegrality (matDivisible_of_same matDivisible_congr_exp matDivisible_rightMap)
open TerminalLatticeApprox (via_table)
open SpreadCodedPAdicIntegrality (subst_qDivisible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def follows (A M m : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift m) ⟶
    same (col (Syn.shift A) (Syn.shift m) (succ (var 0)))
      (rightMap (Syn.shift M) (col (Syn.shift A) (Syn.shift m) (var 0))
        (Syn.shift m) (Syn.shift m) one) (Syn.shift m) one)

def test (p k D A W U b r m j : PTm n) :=
  near p k (rightMap D (col A m j) r m one) (rightMap W (orbit U b r j) r r one) r one

ipra_subst follows [Syn.subst_shift,Syn.shift_subst,subst_same,subst_col,subst_rightMap]
ipra_subst test [subst_near,subst_rightMap,subst_col,subst_orbit]

theorem advance_test (p k D A M W U b r m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] matIntegral p U r r)
    (hb : Γ ⊢[PRAAx] matIntegral p b r one) (ha : Γ ⊢[PRAAx] matIntegral p A m m)
    (f : Γ ⊢[PRAAx] follows A M m)
    (e : Γ ⊢[PRAAx] near p k (rightMap D M r m m) (rightMap U D r r m) r m)
    (g : Γ ⊢[PRAAx] near p k (rightMap U W r r r) (rightMap W U r r r) r r)
    (hj : Γ ⊢[PRAAx] lt (succ j) m) (h : Γ ⊢[PRAAx] test p k D A W U b r m j) :
    Γ ⊢[PRAAx] test p k D A W U b r m (succ j) := by
  ipra_specialize f at j as y with [hj] using [follows,subst_same,subst_col,subst_rightMap]
  let x := col A m j
  let z := orbit U b r j
  have l := right hp e (col_integral ha (le_trans (le_succ_self (succ j)) hj))
  have t := left hp hu h
  have w := right hp g (orbit_integral _ _ _ _ j hp hu hb)
  unfold test
  ipra_rw [orbit_succ] using [subst_near,subst_rightMap]
  refine trans hp (transport (chain (pre D r y) (flip (assoc D M x r m m one)))
    (flip (assoc U D x r r m one)) l) ?_
  exact trans hp t (transport (flip (assoc U W z r r r one)) (flip (assoc W U z r r r one)) w)

#print axioms advance_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
