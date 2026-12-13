import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorPrimitive

/-! The first packet in the inverse chart has the same denominator
property as the second packet in the forward chart. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}




open RationalArithmetic (select select_zero select_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)

theorem first_head (u : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] side u k i ≐ zero ⋏ digit u k i ≐ i :=
  .andI (splitDiagVal_lt _ _ _ _ _ hi) (select_one _ _ _ (sg_lt hi))

theorem first_tail (hi : Γ ⊢[PRAAx] lt i u) (d : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] side u k (k+i) ≐ zero ⋏ digit u k (k+i) ≐ i := by
  have l : Γ ⊢[PRAAx] le k (k+i) := le_add_right _ _
  have m : Γ ⊢[PRAAx] le (k+k) (k+i) := add_le_add_left _ d
  have e : Γ ⊢[PRAAx] lt (k+i) (u+k) := by ipra_le! with [hi]
  exact .andI ((splitDiagVal_tail _ _ _ _ _ m).eqTrans (select_one _ _ _ (sg_lt e)))
    ((select_zero _ _ _ (sg_le l)).eqTrans ((select_one _ _ _ (sg_lt e)).eqTrans (add_monus' _ _)))

theorem first_place (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i u) :
    let v := place u k zero i
    Γ ⊢[PRAAx] lt v (two*u) ⋏ (lt v k ⋎ le (k+k) v) ⋏ side u k v ≐ zero ⋏ digit u k v ≐ i := by
  dsimp only
  ipra_cases (lt_or_le i k) as [a,b] with [hk,hi]
  · ipra_rw [(place_left u a).andE₁] using [subst_side,subst_digit]
    exact .andI (by ipra_le! with [hi]) (.andI (.orI₁ a) (first_head u a))
  · ipra_rw [(place_right u b).andE₁] using [subst_side,subst_digit]
    exact .andI (by ipra_le! with [hi,hk]) (.andI (.orI₂ (add_le_add_left _ b)) (first_tail hi b))

theorem first_row (A B : PTm n) (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i u) :
    Γ ⊢[PRAAx] matchesRow (rear A B u k) A (place u k zero i) (u*zero+i) (two*u) := by
  have t := first_place hk hi
  have h := rear_row A B k t.andE₁
  unfold packet index at h
  ipra_rw [select_zero _ A B t.andE₂.andE₂.andE₁,t.andE₂.andE₂.andE₁,t.andE₂.andE₂.andE₂] at h
    using [subst_matchesRow]
  exact h

#print axioms first_head
#print axioms first_tail
#print axioms first_place
#print axioms first_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
