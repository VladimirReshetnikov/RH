import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSimilitude

/-! Undo the two factors of the common denominator in a pullback.
Both arguments of a trace form are rescaled at once. -/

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
open GaussianRationalHorner (ofGaussian)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexLogarithmRemainder (oneCode)

def divideMap (U c N : PTm n) := matScale (ofGaussian oneCode c) U N N

theorem divide_clear (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] canonicalCells A N N) :
    Γ ⊢[PRAAx] same (divideMap (clearMap A c N) c N) A N N :=
  chain (matScale_mul _ _ _ _ _) (chain (matScale_congr
    ((qmul_commutative _ _).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hc)) (same_refl _ _ _))
    (matScale_one _ _ _ h))

theorem clear_divide (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] canonicalCells A N N) :
    Γ ⊢[PRAAx] same (clearMap (divideMap A c N) c N) A N N :=
  chain (matScale_mul _ _ _ _ _) (chain (matScale_congr
    (qmul_naturalPoint_ofGaussian_oneCode hc) (same_refl _ _ _)) (matScale_one _ _ _ h))

theorem divide_pull (hc : Γ ⊢[PRAAx] le one c) (a : Γ ⊢[PRAAx] canonicalCells A N N)
    (g : Γ ⊢[PRAAx] canonicalCells G N N)
    (h : Γ ⊢[PRAAx] same (pull G A N) (clearMap G (c*c) N) N N) :
    Γ ⊢[PRAAx] same (pull G (divideMap A c N) N) G N N := by
  let Y := divideMap A c N
  have u := chain (flip (scale_pull G Y N c))
    (chain (pull_congr (same_refl _ _ _) (clear_divide hc a)) h)
  have d := Common.one_le_mul _ _ hc hc
  exact chain (flip (divide_clear d (rightMap_canonical _ _ _ _ _)))
    (chain (matScale_congr (.eqRefl _) u) (divide_clear d g))

#print axioms divide_clear
#print axioms clear_divide
#print axioms divide_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
