import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClearedBases

/-! A rational isometry of denominator c gives an integral map
with pullback scaled by c squared. Read the tower diagonal
bounds without estimating any entry of the basis change. -/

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
open SpreadCodedShellBounds (tower_lattice_isometry_bound int_box_of_positive_sub)
open SpreadCodedTowerBoxes (tower_lattice_inv_diag_bound tower_lattice_diag_bound)
open GaussianPositiveRealArithmetic (positive_congr)

theorem scale_pull (G X N c : PTm n) :
    let z := naturalPoint c
    Γ ⊢[PRAAx] same (pull G (matScale z X N N) N)
      (matScale (naturalPoint (c*c)) (pull G X N) N N) N N := by
  intro z
  let Z := matScale z X N N
  have adj := chain (Γ := Γ) (adjoint_scale z X N N)
    (matScale_congr (point_naturalPoint c) (same_refl _ _ _))
  refine chain (post (rightMap G Z N N N) N adj) (chain (rightMap_scale_left _ _ _ _ _ _) ?_)
  have g := chain (Γ := Γ) (pre (adjoint X N N) N (rightMap_scale_right z G X N N N))
    (rightMap_scale_right _ _ _ _ _ _)
  exact chain (matScale_congr (.eqRefl z) g) (chain (matScale_mul _ _ _ _ _)
    (matScale_congr (natural_point_mul _ _) (same_refl _ _ _)))

def clearMap (X c N : PTm n) := matScale (naturalPoint c) X N N

ipra_subst clearMap [subst_matScale,subst_naturalPoint]

def magnitude (Y i j : PTm n) := zabs (numeratorOf (fstT (cell Y i j)))

theorem scaled_square (s e : PTm n)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells (clearMap X c (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (width s e)) :
    let a := magnitude (clearMap X c (width s e)) i j
    Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (num 147840*(c*c*(num 4620*halfRank s e))) := by
  intro a
  let G := towerLattice s e
  let U := clearMap X c (width s e)
  let H := matScale (naturalPoint (c*c)) G (width s e) (width s e)
  have h := chain (scale_pull G X (width s e) c) (matScale_congr (.eqRefl _) iso)
  have b := tower_lattice_isometry_bound s e U H i j (integer_canonical int) h hi hj
  have u := tower_lattice_inv_diag_bound s e i hi
  have v := tower_lattice_diag_bound s e j hj
  have r := (matScale_at (naturalPoint (c*c)) G _ _ _ _ hj hj).eqTrans
    ((qmul_congr (.eqRefl (naturalPoint (c*c))) v.andE₁).eqTrans (natural_point_mul _ _))
  have t := (qmul_congr u.andE₁ r).eqTrans (natural_point_mul _ _)
  exact le_trans (int_box_of_positive_sub (integerCells_at int hi hj)
    (positive_congr (qsub_congr t (.eqRefl _)) b))
      (Common.mul_le_mul u.andE₂.andE₂ (mul_le_mul_left _ v.andE₂.andE₂))

#print axioms scale_pull
#print axioms scaled_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
