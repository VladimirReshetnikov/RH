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


open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer)

theorem clear_integer (c : PTm n) (h : Γ ⊢[PRAAx] integerCells X N) :
    Γ ⊢[PRAAx] integerCells (clearMap X c N) N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h] using [subst_isIntCell,subst_cell,subst_clearMap,subst_integerCells]
  exact isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qmul (isIntCell_natural _) (integerCells_at h hi hj))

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
