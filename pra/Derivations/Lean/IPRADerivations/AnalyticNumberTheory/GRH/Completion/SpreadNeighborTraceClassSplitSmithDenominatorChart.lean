import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorProduct

/-! Remove the right Smith basis by its integral inverse. Integrality
of the second packet of a doubled matrix therefore forces integrality
of the residual factor itself. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_congr_same)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}

open GaussianRationalRightMapRank (right_map_shape)

theorem residual_product (hk : Γ ⊢[PRAAx] le k u)
    (h : Γ ⊢[PRAAx] ready (doubled D u) (chart (frame x w) L R u k) (two*u) k) :
    Γ ⊢[PRAAx] integerCells (rightMap D R u u u) u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hk,h] using [subst_isIntCell,subst_cell,subst_rightMap,subst_ready,
    subst_doubled,subst_chart,subst_frame]
  exact residual_cell hk hi hj h

theorem reverse_integer (a : Γ ⊢[PRAAx] integerCells K u)
    (h : Γ ⊢[PRAAx] same (rightMap K R u u u) (matId u) u u) :
    Γ ⊢[PRAAx] same (rightMap R K u u u) (matId u) u u := by
  have e := rightMap_id_left _ _ _ (integer_canonical a)
  have t := reverse_pair (right_map_shape _ _ _ _ _) (chain (post R u e) h)
  exact chain (pre R u (flip e)) t

theorem remove_basis (a : Γ ⊢[PRAAx] integerCells K u)
    (h : Γ ⊢[PRAAx] same (rightMap K R u u u) (matId u) u u)
    (d : Γ ⊢[PRAAx] canonicalCells D u u)
    (f : Γ ⊢[PRAAx] integerCells (rightMap D R u u u) u) :
    Γ ⊢[PRAAx] integerCells D u := by
  have e := chain (assoc D R K u u u u) (chain (pre D u (reverse_integer a h))
    (rightMap_id_right _ _ _ d))
  exact integerCells_congr_same (flip e) (integerCells_rightMap f a)

theorem integral_real (s e p : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (d : Γ ⊢[PRAAx] canonicalCells D (halfRank s e) (halfRank s e))
    (h : Γ ⊢[PRAAx] ready (doubled D (halfRank s e)) (towerChart s e p k) (width s e) k) :
    Γ ⊢[PRAAx] integerCells D (halfRank s e) := by
  have b := valid_tower (Γ := Γ) s e
  unfold valid compatible at b
  ipra_rcases b as ⟨_,_,_,a,_,r,_⟩
  exact remove_basis a r d (residual_product hk h)

#print axioms residual_product
#print axioms reverse_integer
#print axioms remove_basis
#print axioms integral_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
