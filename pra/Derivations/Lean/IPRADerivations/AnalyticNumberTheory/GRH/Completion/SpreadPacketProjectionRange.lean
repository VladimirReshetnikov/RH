import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameGenerators
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionStable

/-! Project onto the columns of the packet sum. Duplicate generators contribute no extra dimension. The projection fixes the original columns entry by entry. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_length table_row_length subst_table)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadPacketAction
open SpreadMatrixTrace (same row tr)
open SpreadProjectorSize (onto subst_onto)
open SpreadProjectionPairing (orthogonal)
open SpreadSplit.RegularFrame (contains generator projection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def range (r : PTm 2) (A G K C y : PTm n) := onto (kernel r A G K C y) (K*C) (K*C)
ipra_subst range

theorem shape_sum (r : PTm 2) (A G K C y : PTm n) :
    Γ ⊢[PRAAx] shape (kernel r A G K C y) (K*C) (K*C) := by
  refine .andI (table_length _ _ _ _) ?_
  unfold kernel
  ipra_enter [hi] using [subst_table]
  exact table_row_length _ _ _ _ _ hi

theorem canonical_sum (r : PTm 2) (A G K C y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (K*C)) (hj : Γ ⊢[PRAAx] lt j (K*C)) :
    Γ ⊢[PRAAx] canonical (cell (kernel r A G K C y) i j) :=
  canonical_congr (kernel_at _ _ _ _ _ _ _ _ hi hj) (sum_canonical _ _ _)

theorem range_projection (r : PTm 2) (A G K C y : PTm n) :
    Γ ⊢[PRAAx] orthogonal (range r A G K C y) (K*C) :=
  projection _ _ _ (shape_sum r A G K C y)

theorem range_dimension (r : PTm 2) (A G K C y : PTm n) :
    Γ ⊢[PRAAx] tr (range r A G K C y) (K*C) ≐ naturalPoint (rank (kernel r A G K C y) (K*C) (K*C)) :=
  SpreadSplit.RegularFrame.trace _ _ _ (shape_sum _ _ _ _ _ _)

theorem range_columns (r : PTm 2) (A G K C y : PTm n) :
    Γ ⊢[PRAAx] contains (range r A G K C y) (kernel r A G K C y) (K*C) (K*C) := by
  unfold contains same row range
  ipra_enter [hi,hj] using [subst_cell,subst_rightMap,subst_kernel,subst_onto]
  exact (generator _ _ _ _ _ (shape_sum _ _ _ _ _ _) hi hj).eqTrans
    (recode_eq _ (canonical_sum _ _ _ _ _ _ _ _ hi hj))

#print axioms shape_sum
#print axioms canonical_sum
#print axioms range_projection
#print axioms range_dimension
#print axioms range_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
