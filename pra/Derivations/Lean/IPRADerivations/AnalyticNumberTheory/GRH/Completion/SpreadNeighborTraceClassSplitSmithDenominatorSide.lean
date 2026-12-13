import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryOverlap

/-! Locate the second packet of a partial Smith chart. Its first
k columns are divided by the prime, and the rest are unscaled. -/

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

theorem second_head (hk : Γ ⊢[PRAAx] le k u) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] side u k (k+j) ≐ one ⋏ digit u k (k+j) ≐ j := by
  have l : Γ ⊢[PRAAx] le k (k+j) := le_add_right _ _
  have m : Γ ⊢[PRAAx] lt (k+j) (k+k) := by ipra_le! with [hj]
  have d : Γ ⊢[PRAAx] lt (k+j) (u+k) := by ipra_le! with [hk,hj]
  exact .andI (splitDiagVal_mid _ _ _ _ _ l m)
    ((select_zero _ _ _ (sg_le l)).eqTrans ((select_one _ _ _ (sg_lt d)).eqTrans (add_monus' _ _)))

theorem second_tail (hk : Γ ⊢[PRAAx] le k u) (hj : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] side u k (u+j) ≐ one ⋏ digit u k (u+j) ≐ j := by
  have l : Γ ⊢[PRAAx] le k (u+j) := by ipra_le! with [hk]
  have m : Γ ⊢[PRAAx] le (k+k) (u+j) := Common.add_le_add hk hj
  have d : Γ ⊢[PRAAx] le (u+k) (u+j) := add_le_add_left _ hj
  exact .andI ((splitDiagVal_tail _ _ _ _ _ m).eqTrans (select_zero _ _ _ (sg_le d)))
    ((select_zero _ _ _ (sg_le l)).eqTrans ((select_zero _ _ _ (sg_le d)).eqTrans (add_monus' _ _)))

theorem second_place (hk : Γ ⊢[PRAAx] le k u) (hj : Γ ⊢[PRAAx] lt j u) :
    let v := place u k one j
    Γ ⊢[PRAAx] lt v (two*u) ⋏ le k v ⋏ side u k v ≐ one ⋏ digit u k v ≐ j := by
  dsimp only
  ipra_cases (lt_or_le j k) as [a,b] with [hk,hj]
  · ipra_rw [(place_left u a).andE₂] using [subst_side,subst_digit]
    exact .andI (by ipra_le! with [hk,hj]) (.andI (le_add_right _ _) (second_head hk a))
  · ipra_rw [(place_right u b).andE₂] using [subst_side,subst_digit]
    exact .andI (by ipra_le! with [hj]) (.andI (le_trans hk (le_add_right _ _)) (second_tail hk b))

theorem second_col (A B : PTm n) (hk : Γ ⊢[PRAAx] le k u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] matchesCol (front A B u k) B (place u k one j) (u*one+j) (two*u) := by
  have t := second_place hk hj
  have h := front_col A B k t.andE₁
  unfold packet index at h
  ipra_rw [select_one _ A B t.andE₂.andE₂.andE₁,t.andE₂.andE₂.andE₁,t.andE₂.andE₂.andE₂] at h
    using [subst_matchesCol]
  exact h

#print axioms second_head
#print axioms second_tail
#print axioms second_place
#print axioms second_col

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
