import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovHankel

/-! Single columns of rectangular products are again products.
Use width one throughout to reuse the matrix congruence lemmas. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sliceBody : PTm 3 := cell (fstT (var 2)) (var 0) (sndT (var 2))
def col (A r j : PTm n) := table sliceBody r one (pairT A j)
ipra_subst col

theorem only_zero (j : PTm n) (hj : Γ ⊢[PRAAx] lt j one) : Γ ⊢[PRAAx] j ≐ zero :=
  (monus_zero j).eqSymm.eqTrans ((succ_monus_succ _ _).eqSymm.eqTrans hj)

theorem col_at (A r j i t : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (ht : Γ ⊢[PRAAx] lt t one) :
    Γ ⊢[PRAAx] cell (col A r j) i t ≐ cell A i j := by
  refine (table_lookup sliceBody r one _ i t hi ht).eqTrans ?_
  ipra_eval [sliceBody]

theorem col_product (A B r s m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same (col (rightMap A B r s m) r j) (rightMap A (col B s j) r s one) r one := by
  unfold same row
  ipra_enter [hi,ht] with [hj] using [subst_col,subst_rightMap]
  refine (col_at _ _ _ _ _ hi ht).eqTrans ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi ht).eqSymm))
  unfold GaussianRationalMatrixFiniteSums.scalarDot
  ipra_qsum_congr [hk] with [ht] using [subst_col,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (col_at _ _ _ _ _ hk ht).eqSymm).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem col_integral {p A r m j : PTm n}
    (h : Γ ⊢[PRAAx] matIntegral p A r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matIntegral p (col A r j) r one := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,ht] with [h,hj] using [subst_col,subst_matIntegral]
  exact qDivisible_congr _ _ (col_at _ _ _ _ _ hi ht).eqSymm (matDivisible_at h hi hj)

theorem col_orbit (U b r m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same (col (columns U b r m) r j) (orbit U b r j) r one := by
  unfold same row
  ipra_enter [hi,ht] with [hj] using [subst_col,subst_columns,subst_orbit]
  ipra_rw [only_zero _ ht] using [subst_cell]
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqTrans (column_at _ _ _ _ _ _ hi hj)

#print axioms only_zero
#print axioms col_at
#print axioms col_product
#print axioms col_integral
#print axioms col_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
