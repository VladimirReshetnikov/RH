import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorExact

/-! At the first change of packet rank, the two unscaled charts share
a column. The row of the inverse chart reads it as a unit. -/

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




open RationalArithmetic (select_zero)
open GaussianRationalLagrangeCardinals (delta_equal)

theorem first_col_at (A B : PTm n) (hj : Γ ⊢[PRAAx] lt j (two*u))
    (g : Γ ⊢[PRAAx] side u k j ≐ zero ⋏ digit u k j ≐ i) :
    Γ ⊢[PRAAx] matchesCol (front A B u k) A j (u*zero+i) (two*u) := by
  have h := front_col A B k hj
  unfold packet index at h
  ipra_rw [select_zero _ A B g.andE₁,g.andE₁,g.andE₂] at h using [subst_matchesCol]
  exact h

theorem first_change (X L R : PTm n) (hk : Γ ⊢[PRAAx] le k u)
    (hl : Γ ⊢[PRAAx] lt l k) :
    Γ ⊢[PRAAx] matchesCol (chart X L R u l) (chart X L R u k) (l+l) l (two*u) := by
  have t := lt_of_lt_of_le hl hk
  have a := first_col_at (kron X L two two u u) (kron X R two two u u)
    (by ipra_le! with [t] : Γ ⊢[PRAAx] lt (l+l) (two*u)) (first_tail t (le_refl _))
  have b := first_col_at (kron X L two two u u) (kron X R two two u u)
    (by ipra_le! with [t] : Γ ⊢[PRAAx] lt l (two*u)) (first_head u hl)
  unfold chart matchesCol
  refine .allI (.impI ?_)
  exact (a.allOpen.wk.impE Prf.hyp0).eqTrans (b.allOpen.wk.impE Prf.hyp0).eqSymm

theorem change_cell (s e p : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hl : Γ ⊢[PRAAx] lt l k) :
    let N := width s e
    Γ ⊢[PRAAx] cell (rightMap (towerBack s e p k) (towerChart s e p l) N N N) l (l+l) ≐ qone := by
  let N := width s e
  have g : Γ ⊢[PRAAx] matchesCol (towerChart s e p l) (towerChart s e p k) (l+l) l N :=
    first_change _ _ _ hk hl
  have t := lt_of_lt_of_le hl hk
  have a : Γ ⊢[PRAAx] lt l (two*halfRank s e) := by ipra_le! with [t]
  have b : Γ ⊢[PRAAx] lt (l+l) (two*halfRank s e) := by ipra_le! with [t]
  have v := select_right (towerBack s e p k) b a g
  unfold matchesCol at v
  ipra_specialize v at l as h with [a] using [subst_cell]
  exact h.eqTrans ((read (integral_frame s e p hk).andE₂.andE₂.andE₂ a a).eqTrans
    ((matId_at _ _ _ a a).eqTrans (delta_equal _ _ (.eqRefl _))))

#print axioms first_col_at
#print axioms first_change
#print axioms change_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
