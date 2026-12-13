import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithMarkedInverse

/-! Clear the global transition matrices by the split prime. This
uses unimodularity of the Smith charts in both directions. -/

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


theorem copy_cells (h : Γ ⊢[PRAAx] same A B N N) (b : Γ ⊢[PRAAx] integerCells B N) :
    Γ ⊢[PRAAx] integerCells A N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h,b] using [subst_same,subst_integerCells,subst_cell,subst_isIntCell]
  exact isIntCell_congr (read h hi hj).eqSymm (integerCells_at b hi hj)

theorem cleared_bases (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    let z := naturalPoint p
    Γ ⊢[PRAAx] integerCells (matScale z (outbound s e p k) N N) N ⋏
      integerCells (matScale z (inbound s e p k) N N) N := by
  have t := integral_frame s e p hk
  have a := isIntCell_natural (Γ := Γ) p
  have b := isIntCell_congr (qmul_naturalPoint_ofGaussian_oneCode hp).eqSymm isIntCell_qone
  have u := scaled_diag k (width s e) (isIntCell_qmul a a) b
  have v := scaled_diag k (width s e) b (isIntCell_qmul a a)
  exact .andI (copy_cells (flip (rightMap_scale_right _ _ _ _ _ _)) (integerCells_rightMap t.andE₁ u))
    (copy_cells (flip (rightMap_scale_left _ _ _ _ _ _)) (integerCells_rightMap v t.andE₂.andE₁))

theorem clear_product (a : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint p) A N N) N)
    (b : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint q) B N N) N) :
    Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (p*q)) (rightMap A B N N N) N N) N := by
  have u := chain (Γ := Γ) (rightMap_scale_left (naturalPoint p) A (matScale (naturalPoint q) B N N) N N N)
    (matScale_congr (.eqRefl _) (rightMap_scale_right _ _ _ _ _ _))
  have v := chain (Γ := Γ) (matScale_mul (naturalPoint p) (naturalPoint q) (rightMap A B N N N) N N)
    (matScale_congr (natural_point_mul p q) (same_refl _ _ _))
  exact copy_cells (flip (chain u v)) (integerCells_rightMap a b)

#print axioms copy_cells
#print axioms cleared_bases
#print axioms clear_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
