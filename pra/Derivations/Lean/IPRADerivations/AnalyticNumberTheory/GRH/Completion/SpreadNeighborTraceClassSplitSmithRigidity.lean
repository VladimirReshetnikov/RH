import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPairBox

/-! A single tower form suffices to force vanishing of the lower-left
block of an integral self-isometry. The same holds for the second
coefficient of a CM similitude of multiplier c² with c ≤ 18. -/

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
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalHorner (qzero)
open GaussianRationalNaturalScale (natural_point_one)

private theorem equal_zero_of_zero_absolute (x : PTm n)
    (h : Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero) : Γ ⊢[PRAAx] RationalArgmin.rationalEq x scalarZero := by
  let a := numeratorOf x
  have lhs : Γ ⊢[PRAAx] le a.pos a.neg := Common.add_eq_zero_left h
  have rhs : Γ ⊢[PRAAx] le a.neg a.pos := Common.add_eq_zero_left ((add_comm _ _).eqTrans h)
  have noNum : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat zero) := by
    change Γ ⊢[PRAAx] a.pos + zero ≐ zero + a.neg
    exact (add_zero _).eqTrans ((le_antisymm lhs rhs).eqTrans (zero_add _).eqSymm)
  have scalarNum := ZT.toZ_eq (RationalGaussianEmbedding.scalar_zero_represents (Γ := Γ) one)
  apply RationalArithmetic.value_equality
  apply ZT.derive
  have noNumValue := ZT.toZ_eq noNum
  simp [ZT.toZ_mul,ZT.toZ_ofNat] at scalarNum
  simp [a,ZT.toZ_ofNat] at noNumValue
  simp [ZT.toZ_mul,ZT.toZ_ofNat,noNumValue,← scalarNum]

private theorem zero_of_short (b : Γ ⊢[PRAAx] integerCells B N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (u : Γ ⊢[PRAAx] lt (num 18 * magnitude B i j) (num 18)) :
    Γ ⊢[PRAAx] cell B i j ≐ qzero := by
  have z : Γ ⊢[PRAAx] magnitude B i j ≐ zero := by
    refine .orE (zero_or_succ _) Prf.hyp0 ?_
    exact le_lt_absurd _ (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (Order.zero_lt_of_eq_succ Prf.hyp0))) u.wk
  exact (integerCells_at b hi hj).andE₂.eqTrans
    ((RationalGaussianEmbedding.zero_iff _).iffMpr (equal_zero_of_zero_absolute _ z))

theorem lower_zero (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hsmall : Γ ⊢[PRAAx] le c (num 18))
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] similitude s e c A B)
    (hi : Γ ⊢[PRAAx] lt i (halfRank s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] cell B i j ≐ qzero := by
  exact zero_of_short b hi hj (lt_of_lt_of_le (pair_box s e hc a b h hi hj).andE₂ hsmall)

theorem tower_lower_zero (s e : PTm n)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells X (width s e))
    (hi : Γ ⊢[PRAAx] lt i (halfRank s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] cell X (halfRank s e + i) j ≐ qzero := by
  have h : Γ ⊢[PRAAx] same (clearMap X one (width s e)) X (width s e) (width s e) :=
    chain (matScale_congr natural_point_one (same_refl _ _ _))
      (matScale_one _ _ _ (integer_canonical int))
  have y := copy_cells h int
  have u := lower_cancel s e _ (le_refl one) (lower_square s e iso y hi hj)
  have z := zero_of_short y (second_lt s e hi) (first_lt s e hj) (lt_of_lt_of_le u (by ipra_le!))
  exact (read h (second_lt s e hi) (first_lt s e hj)).eqSymm.eqTrans z

#print axioms lower_zero
#print axioms tower_lower_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
