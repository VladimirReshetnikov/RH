import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithLowerDiag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPairCriterion

/-! The search for integral CM similitudes of multiplier c² needs
only |A| < 3c and 18|B| < c, entry by entry. -/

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
open SpreadNeighborOrdinaryConductor (tower_totient)
open SpreadCodedTraceFamily (integerCells_codedRealify codedRealify_canonical
  codedRealify_block00 codedRealify_block10)

theorem lower_cancel (s e a : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (num 64*(c*c*(two*halfRank s e)))) :
    Γ ⊢[PRAAx] lt (num 18*a) c := by
  let q := modulus s e
  let r := num 3*pw (num 3) e*pw two s
  have cnt : Γ ⊢[PRAAx] halfRank s e ≐ num 3840*r := tower_totient _ _
  have pos : Γ ⊢[PRAAx] le one (r*(c*c)) := by ipra_pos with [hc] using [r]
  have gap : Γ ⊢[PRAAx] lt (num 159252480) (num 170736720) :=
    Foundations.NumeralPrimes.num_lt (by norm_num)
  have strict : Γ ⊢[PRAAx] lt (num 324*(num 64*(c*c*(two*halfRank s e))))
      (num 9239*q*(c*c)) := by
    ipra_rw [cnt]
    refine lt_congr ?_ ?_ (Order.mul_lt_mul_right pos gap) <;> simp only [q,modulus,r] <;> ipra_ring
  have t : Γ ⊢[PRAAx] lt (num 9239*q*(num 18*a*(num 18*a))) (num 9239*q*(c*c)) :=
    lt_congr (by unfold q; ipra_ring) (.eqRefl _) (lt_of_le_of_lt (mul_le_mul_left _ h) strict)
  refine .orE (lt_or_le (num 18*a) c) Prf.hyp0 ?_
  exact le_lt_absurd _ (mul_le_mul_left _ (Common.mul_le_mul Prf.hyp0 Prf.hyp0)) t.wk

theorem magnitude_congr {u v : PTm n} (h : Γ ⊢[PRAAx] cell A i j ≐ cell B u v) :
    Γ ⊢[PRAAx] magnitude A i j ≐ magnitude B u v := by
  unfold magnitude
  ipra_rw [h] using [Foundations.GapDecision.subst_zabs,RationalSupMetric.subst_numeratorOf]

theorem pair_box (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] similitude s e c A B)
    (hi : Γ ⊢[PRAAx] lt i (halfRank s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] lt (magnitude A i j) (num 3*c) ⋏ lt (num 18*magnitude B i j) c := by
  have t := (rational_cm s e hc a b h).andE₁
  have d := clear_divide hc (codedRealify_canonical A B (halfRank s e))
  have int := copy_cells d (integerCells_codedRealify a b)
  have p := (read d (first_lt s e hi) (first_lt s e hj)).eqTrans
    (codedRealify_block00 (integer_canonical a) hi hj)
  have q := (read d (second_lt s e hi) (first_lt s e hj)).eqTrans
    (codedRealify_block10 (integer_canonical b) hi hj)
  exact .andI (lt_congr (magnitude_congr p) (.eqRefl _) (small_box s e hc t int (first_lt s e hi) hj))
    (lt_congr (congrMul (.eqRefl _) (magnitude_congr q)) (.eqRefl _)
      (lower_cancel s e _ hc (lower_square s e t int hi hj)))

#print axioms lower_cancel
#print axioms magnitude_congr
#print axioms pair_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
