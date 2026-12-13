import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovAll

/-! Use descending coordinates for the companion step and ascending
coordinates for the charged multiplication matrix. Reversing their
common index leaves the rectangular product unchanged. -/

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
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalFiniteSumReversal (sum_reverse reverse_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def downBody : PTm 3 :=
  cell (fstT (var 2)) (slot (sndT (var 2)) (var 0)) (var 1)
private def backBody : PTm 3 :=
  cell (fstT (var 2)) (var 0) (slot (sndT (var 2)) (var 1))

def down (A m : PTm n) := table downBody m m (pairT A m)
def back (C r m : PTm n) := table backBody r m (pairT C m)
ipra_subst down
ipra_subst back

theorem down_at (A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (down A m) i j ≐ cell A (slot m i) j := by
  refine (table_lookup downBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [downBody,slot]

theorem back_at (C r m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (back C r m) i j ≐ cell C i (slot m j) := by
  refine (table_lookup backBody r m _ i j hi hj).eqTrans ?_
  ipra_eval [backBody,slot]

theorem down_integral (p A m : PTm n) (ha : Γ ⊢[PRAAx] matIntegral p A m m) :
    Γ ⊢[PRAAx] matIntegral p (down A m) m m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [ha] using [subst_down,subst_matIntegral]
  exact qDivisible_congr _ _ (down_at _ _ _ _ hi hj).eqSymm (matDivisible_at ha (slot_range _ _ hi) hj)

theorem reverse_product (C A r m : PTm n) :
    Γ ⊢[PRAAx] same (rightMap C A r m m) (rightMap (back C r m) (down A m) r m m) r m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_back,subst_down,subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold GaussianRationalMatrixFiniteSums.scalarDot
  refine (sum_reverse scalarBody _ _).eqSymm.eqTrans ?_
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi,hj] using [GaussianRationalFiniteSumReversal.data,
    subst_back,subst_down,subst_scalarData]
  exact (reverse_body_at scalarBody _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (back_at _ _ _ _ _ hi hk).eqSymm (down_at _ _ _ _ hk hj).eqSymm).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm))

#print axioms down_at
#print axioms back_at
#print axioms down_integral
#print axioms reverse_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
