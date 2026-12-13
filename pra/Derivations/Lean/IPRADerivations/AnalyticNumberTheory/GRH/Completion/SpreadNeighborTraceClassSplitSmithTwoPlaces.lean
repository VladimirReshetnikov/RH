import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRestorePair

/-! If the square of p q clears the denominator of a matrix, it
suffices to test integrality at p and q. The same argument
allows p and q to coincide. -/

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
open SpreadCodedPAdicIntegrality
open SpreadCodedAdaptedNeighbor (integerCells_of_matScale_pow_and_matIntegral)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell matIntegral_of_integerCells)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

theorem two_places (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (x : Γ ⊢[PRAAx] canonicalCells X N N)
    (d : Γ ⊢[PRAAx] integerCells (clearMap X (p*(p*q*q)) N) N)
    (a : Γ ⊢[PRAAx] matIntegral p X N N) (b : Γ ⊢[PRAAx] matIntegral q X N N) :
    Γ ⊢[PRAAx] integerCells X N := by
  let v := naturalPoint (pw q two)
  have e : Γ ⊢[PRAAx] pw p two * pw q two ≐ p*(p*q*q) :=
    (congrMul (Common.pw_two p) (Common.pw_two q)).eqTrans (by ipra_ring)
  have z : Γ ⊢[PRAAx] qmul (naturalPoint (pw p two)) v ≐ naturalPoint (p*(p*q*q)) := by
    refine (natural_point_mul _ _).eqTrans ?_
    ipra_rw [e] using [subst_naturalPoint]
  have u := copy_cells (chain (matScale_mul _ _ _ _ _) (matScale_congr z (same_refl _ _ _))) d
  have t := matDivisible_congr_exp (zero_add zero) (matDivisible_matScale hp
    (qIntegral_of_isIntCell hp (isIntCell_natural (pw q two))) a)
  have y := integerCells_of_matScale_pow_and_matIntegral hp (matScale_canonical _ _ _ _) u t
  exact integerCells_of_matScale_pow_and_matIntegral hq x y b

theorem recover_denominator (s e : PTm n) {l : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (x : Γ ⊢[PRAAx] integerCells X (width s e)) :
    let N := width s e
    Γ ⊢[PRAAx] integerCells (clearMap (recover s e p k q l X) (p*(p*q*q)) N) N := by
  have d := copy_cells (clear_divide (Common.one_le_mul _ _ hp hq) (integer_canonical x)) x
  exact clear_product (cleared_bases s e hp hk).andE₂
    (clear_product d (cleared_bases s e hq hl).andE₁)

#print axioms two_places
#print axioms recover_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
