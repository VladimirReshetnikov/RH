import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithMarkedInverse

/-! Transport clearing scalars through equality and products. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells integerCells_congr_same integerCells_rightMap)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale)
open SpreadCodedLatticeGeometry (rightMap_scale_natural)
open SpreadMatrixTrace (same flip)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N A B p q : PTm n}

theorem copy_cells (h : Γ ⊢[PRAAx] same A B N N) (b : Γ ⊢[PRAAx] integerCells B N) :
    Γ ⊢[PRAAx] integerCells A N :=
  integerCells_congr_same h b

theorem clear_product (a : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint p) A N N) N)
    (b : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint q) B N N) N) :
    Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (p*q)) (rightMap A B N N N) N N) N :=
  copy_cells (flip (rightMap_scale_natural p q A B N N N)) (integerCells_rightMap a b)

#print axioms copy_cells
#print axioms clear_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
