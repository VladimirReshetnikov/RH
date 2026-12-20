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
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (positive_congr)
open GaussianIntegerCells (integerCells integerCells_at)
open SpreadCodedMatrixAlgebra (matScale matScale_at matScale_congr subst_matScale)
open SpreadCodedLatticeGeometry (pull_scale_natural)
open SpreadMatrixTrace (same chain)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width modulus)
open SpreadNeighborTraceForm (pull)
open SpreadCodedTowerHenselSeed (towerLatticeInv)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedShellBounds (tower_lattice_isometry_bound int_box_of_positive_sub)
open SpreadCodedTowerBoxes (tower_lattice_inv_diag_bound tower_lattice_diag_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X c j i : PTm n}

theorem scale_pull (G X N c : PTm n) :
    let z := naturalPoint c
    Γ ⊢[PRAAx] same (pull G (matScale z X N N) N)
      (matScale (naturalPoint (c*c)) (pull G X N) N N) N N :=
  pull_scale_natural G X N c

def clearMap (X c N : PTm n) := matScale (naturalPoint c) X N N

ipra_subst clearMap [subst_matScale,subst_naturalPoint]

def magnitude (Y i j : PTm n) := zabs (numeratorOf (fstT (cell Y i j)))

theorem scaled_square_of_diagonal (s e : PTm n) {u v : PTm n}
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells (clearMap X c (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (width s e))
    (hu : Γ ⊢[PRAAx] cell (towerLatticeInv s e) i i ≐ naturalPoint u)
    (hv : Γ ⊢[PRAAx] cell (towerLattice s e) j j ≐ naturalPoint v) :
    let a := magnitude (clearMap X c (width s e)) i j
    Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (u*(c*c*v)) := by
  intro a
  let G := towerLattice s e
  let U := clearMap X c (width s e)
  let H := matScale (naturalPoint (c*c)) G (width s e) (width s e)
  have h := chain (scale_pull G X (width s e) c) (matScale_congr (.eqRefl _) iso)
  have b := tower_lattice_isometry_bound s e U H i j (integer_canonical int) h hi hj
  have r := (matScale_at (naturalPoint (c*c)) G _ _ _ _ hj hj).eqTrans
    ((qmul_congr (.eqRefl (naturalPoint (c*c))) hv).eqTrans (natural_point_mul _ _))
  have t := (qmul_congr hu r).eqTrans (natural_point_mul _ _)
  exact int_box_of_positive_sub (integerCells_at int hi hj)
    (positive_congr (qsub_congr t (.eqRefl _)) b)

theorem scaled_square (s e : PTm n)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells (clearMap X c (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (width s e)) :
    let a := magnitude (clearMap X c (width s e)) i j
    Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (num 147840*(c*c*(num 4620*halfRank s e))) := by
  have u := tower_lattice_inv_diag_bound s e i hi
  have v := tower_lattice_diag_bound s e j hj
  exact le_trans (scaled_square_of_diagonal s e iso int hi hj u.andE₁ v.andE₁)
    (Common.mul_le_mul u.andE₂.andE₂ (mul_le_mul_left _ v.andE₂.andE₂))

#print axioms scale_pull
#print axioms scaled_square_of_diagonal
#print axioms scaled_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
