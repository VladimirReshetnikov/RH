import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorTransport

/-! Multiplying a denominator commutes with extracting the
imaginary block. Dividing the large block back also recovers the
small one whenever the cancelled factor is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (natural_point_mul subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}


open SpreadCodedTraceFamily (unrealify1)

theorem clear_integer (c : PTm n) (h : Γ ⊢[PRAAx] integerCells X N) :
    Γ ⊢[PRAAx] integerCells (clearMap X c N) N :=
  GaussianIntegerCells.integerCells_matScale (isIntCell_natural c) h

theorem clear_twice (X N a b : PTm n) :
    Γ ⊢[PRAAx] same (clearMap X (a*b) N) (clearMap (clearMap X b N) a N) N N :=
  flip (chain (matScale_mul _ _ _ _ _) (matScale_congr (natural_point_mul _ _) (same_refl _ _ _)))

theorem clear_more (a : PTm n) (h : Γ ⊢[PRAAx] integerCells (clearMap X b N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap X (a*b) N) N :=
  copy_cells (clear_twice _ _ _ _) (clear_integer _ h)

theorem clear_again (b : PTm n) (h : Γ ⊢[PRAAx] integerCells (clearMap X a N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap X (a*b) N) N := by
  ipra_rw [mul_comm a b] using [subst_integerCells,subst_clearMap]
  exact clear_more b h

theorem extract_clear (X u a b : PTm n) :
    Γ ⊢[PRAAx] same (unrealify1 (clearMap X (a*b) (two*u)) u)
      (clearMap (unrealify1 (clearMap X b (two*u)) u) a u) u u := by
  unfold same row
  ipra_enter [hi,hj] using [subst_clearMap,SpreadCodedTraceFamily.subst_unrealify1]
  have l := le_congr (by ipra_ring : _ ⊢[PRAAx] Syn.shift (Syn.shift u) + succ (var 1) ≐
    succ (Syn.shift (Syn.shift u) + var 1)) (by ipra_ring : _ ⊢[PRAAx]
      Syn.shift (Syn.shift u) + Syn.shift (Syn.shift u) ≐ two * Syn.shift (Syn.shift u))
    (add_le_add_left _ hi)
  have r := lt_of_lt_of_le hj (le_congr (.eqRefl _) (by ipra_ring : _ ⊢[PRAAx]
      Syn.shift (Syn.shift u) + Syn.shift (Syn.shift u) ≐ two * Syn.shift (Syn.shift u)) (le_add_right _ _))
  refine (SpreadCodedTraceFamily.unrealify1_at _ _ _ _ hi hj).eqTrans ?_
  exact (read (clear_twice _ _ _ _) l r).eqTrans
    ((matScale_at _ _ _ _ _ _ l r).eqTrans ((qmul_congr (.eqRefl _)
      (SpreadCodedTraceFamily.unrealify1_at _ _ _ _ hi hj).eqSymm).eqTrans
      (matScale_at _ _ _ _ _ _ hi hj).eqSymm))

#print axioms clear_integer
#print axioms clear_twice
#print axioms clear_more
#print axioms clear_again
#print axioms extract_clear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
