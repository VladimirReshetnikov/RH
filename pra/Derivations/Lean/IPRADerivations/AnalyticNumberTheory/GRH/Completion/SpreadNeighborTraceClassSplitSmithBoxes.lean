import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBetween
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAmbientBox

/-! The integral search radius in the original coordinates grows
only with the two neighboring factors. With one endpoint fixed
at the base, it only costs the other factor. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc read subst_same)
open SpreadNeighborSplitChart (halfRank progression)
open SpreadNeighborSplitWeak (width modulus)
open SpreadNeighborTraceForm (pull compose)
open SpreadCodedKroneckerDeterminant (integerCells integerRow integerCells_at isIntCell_congr
  subst_integerCells subst_isIntCell isIntCell_natural isIntCell_qmul isIntCell_qone)
open SpreadCodedTowerHenselSeed (towerLatticeInv point_naturalPoint qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadOrthogonalProjector (adjoint)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}


variable {l : PTm n}

theorem between_box (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (x : Γ ⊢[PRAAx] integerCells X (width s e))
    (h : Γ ⊢[PRAAx] same (pull (form s e p k) X (width s e)) (form s e q l) (width s e) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (width s e)) :
    let Y := between s e p k q l X
    Γ ⊢[PRAAx] lt (magnitude (clearMap Y (p*q) (width s e)) i j) (num 124*(p*q)) :=
  ambient_box s e (Common.one_le_mul _ _ hp hq) (between_first s e p k hq hl h)
    (between_integer s e hp hk hq hl x) hi hj

theorem to_base_box (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (x : Γ ⊢[PRAAx] integerCells X (width s e))
    (h : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (form s e p k) (width s e) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (width s e)) :
    let N := width s e
    let Y := rightMap X (inbound s e p k) N N N
    Γ ⊢[PRAAx] integerCells (clearMap Y p N) N ⋏ lt (magnitude (clearMap Y p N) i j) (num 124*p) := by
  intro N Y
  have u := (cleared_bases s e hp hk).andE₂
  have t := copy_cells (flip (rightMap_scale_right _ _ _ _ _ _)) (integerCells_rightMap x u)
  have b := chain (pull_congr (chain h (same_form s e p k)) (same_refl (inbound s e p k) N N))
    (return_isometry s e hp hk)
  exact .andI t (ambient_box s e hp (chain (compose _ _ _ _) b) t hi hj)

theorem from_base_box (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (x : Γ ⊢[PRAAx] integerCells X (width s e))
    (h : Γ ⊢[PRAAx] same (pull (form s e p k) X (width s e)) (towerLattice s e) (width s e) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (width s e)) :
    let N := width s e
    let Y := rightMap (outbound s e p k) X N N N
    Γ ⊢[PRAAx] integerCells (clearMap Y p N) N ⋏ lt (magnitude (clearMap Y p N) i j) (num 124*p) := by
  intro N Y
  have u := (cleared_bases s e hp hk).andE₁
  have t := copy_cells (flip (rightMap_scale_left _ _ _ _ _ _)) (integerCells_rightMap u x)
  exact .andI t (ambient_box s e hp (chain (compose _ _ _ _) h) t hi hj)

#print axioms between_box
#print axioms to_base_box
#print axioms from_base_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
