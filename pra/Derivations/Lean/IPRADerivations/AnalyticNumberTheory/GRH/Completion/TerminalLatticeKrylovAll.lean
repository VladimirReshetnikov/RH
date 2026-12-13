import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovAdvance

/-! At fixed precision the entire product is determined by the image
of the first column and the two operator congruences. -/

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

theorem all_tests (p k D A M W U b r m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] matIntegral p U r r)
    (hb : Γ ⊢[PRAAx] matIntegral p b r one) (ha : Γ ⊢[PRAAx] matIntegral p A m m)
    (f : Γ ⊢[PRAAx] follows A M m)
    (e : Γ ⊢[PRAAx] near p k (rightMap D M r m m) (rightMap U D r r m) r m)
    (g : Γ ⊢[PRAAx] near p k (rightMap U W r r r) (rightMap W U r r r) r r)
    (h : Γ ⊢[PRAAx] near p k (rightMap D (col A m zero) r m one) (rightMap W b r r one) r one)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] test p k D A W U b r m j := by
  ipra_binduct_upto j using [subst_test]
  · unfold test
    ipra_rw [orbit_zero] using [subst_near,subst_rightMap]
    exact h
  · ipra_step [ih,hi] with [hp,hu,hb,ha,f,e,g,hj] using [Fermat.subst_prime,
      subst_matIntegral,subst_follows,subst_near,subst_rightMap,subst_test]
    exact advance_test _ _ _ _ _ _ _ _ _ _ _ hp hu hb ha f e g (le_trans (Order.succ_le_succ hi) hj) ih

theorem all_columns (p k D A M W U b r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] matIntegral p U r r)
    (hb : Γ ⊢[PRAAx] matIntegral p b r one) (ha : Γ ⊢[PRAAx] matIntegral p A m m)
    (f : Γ ⊢[PRAAx] follows A M m)
    (e : Γ ⊢[PRAAx] near p k (rightMap D M r m m) (rightMap U D r r m) r m)
    (g : Γ ⊢[PRAAx] near p k (rightMap U W r r r) (rightMap W U r r r) r r)
    (h : Γ ⊢[PRAAx] near p k (rightMap D (col A m zero) r m one) (rightMap W b r r one) r one) :
    Γ ⊢[PRAAx] near p k (rightMap D A r m m) (rightMap W (columns U b r m) r r m) r m := by
  unfold near matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hu,hb,ha,f,e,g,h] using [Fermat.subst_prime,subst_matIntegral,
    subst_follows,subst_near,subst_col,subst_matSub,subst_rightMap,subst_columns]
  ipra_scope [i,j] sh Δ shifting [D,A,W,U,b,r,m]
  have x := all_tests _ _ _ _ _ _ _ _ _ _ _ hp hu hb ha f e g h hj
  have z := chain (col_product W' (columns U' b' r' m') r' r' m' j hj) (pre W' r' (col_orbit _ _ _ _ _ hj))
  have t := transport (col_product D' A' r' m' m' j hj) z x
  have l := near_at t hi (le_refl one)
  exact qDivisible_congr _ _ ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (qsub_congr (col_at _ _ _ _ _ hi (le_refl one)).eqSymm
      (col_at _ _ _ _ _ hi (le_refl one)).eqSymm)).eqSymm l

#print axioms all_tests
#print axioms all_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
