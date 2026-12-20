import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimTransfer

/-! At every rank and every positive target scale, the imaginary block
vanishes exactly on all unmodified Smith directions. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap subst_clearMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (read chain post subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open SourceCoefficientReductionSignedScalar (subst_signed)
open RationalSupMetric (subst_numeratorOf)
open Ternary (subst_numOf)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalFiberVandermonde (subst_delta)

open SpreadCodedTraceFamily (unrealify1 unrealify1_integer)

open Denominator (imag base_clear extract_clear)
open SpreadCodedTraceFamily (unrealify0_integer)
open GaussianRationalSyntheticDivision (qmul_zero_right)

theorem short_multiple (h : Γ ⊢[PRAAx] isIntCell X)
    (d : Γ ⊢[PRAAx] Y ≐ qmul (naturalPoint q) X)
    (g : Γ ⊢[PRAAx] lt (size Y) q) :
    Γ ⊢[PRAAx] X ≐ qzero ⋏ Y ≐ qzero := by
  have r := (size_congr d).eqTrans ((size_mul (isIntCell_natural _) h).eqTrans
    (congrMul (size_natural _) (.eqRefl _)))
  have b : Γ ⊢[PRAAx] le (size X) zero := by
    ipra_cases (lt_or_le zero (size X)) as [a,v] with [g,r]
    · exact le_lt_absurd _ (le_congr (Common.mul_one_right _) r.eqSymm (mul_le_mul_left _ a)) g
    · exact v
  have e := size_nil h b
  exact .andI e (d.eqTrans ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _)))

theorem extract_imag (X L q : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    let b := fun c => unrealify1 (clearMap X c (two*u)) u
    Γ ⊢[PRAAx] cell (rightMap (b q) L u u u) i j ≐
      qmul (naturalPoint q) (cell (rightMap (b one) L u u u) i j) := by
  have t := extract_clear (Γ := Γ) X u q one
  ipra_rw [Common.mul_one_right q] at t using [subst_same,SpreadCodedTraceFamily.subst_unrealify1,subst_clearMap]
  have g := chain (post L u t) (rightMap_scale_left _ _ _ _ _ _)
  exact (read g hi hj).eqTrans (matScale_at _ _ _ _ _ _ hi hj)

theorem vanish_at (s e p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] maps s e p zero q k X)
    (hk : Γ ⊢[PRAAx] le k j) (hi : Γ ⊢[PRAAx] lt i (halfRank s e))
    (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    let W := halfRank s e
    let v := fun c => cell (rightMap (imag s e p zero q k X c) (basis s e) W W W) i j
    Γ ⊢[PRAAx] v one ≐ qzero ⋏ v q ≐ qzero := by
  have t := le_trans hk (le_of_lt hj)
  have a := between_first s e p zero hq t h.andE₂.andE₁
  have b := between_second s e p zero hq t h.andE₂.andE₂
  have g := cleared_real s e q (rightMap_canonical _ _ _ _ _) a b
  have d := base_clear s e p hq t h
  have r := transformed_small s e hq (unrealify0_integer d) (unrealify1_integer d)
    (trace_similitude s e q _ _ g a) hi hj
  exact short_multiple (tail_integral s e p hq h hk hi hj).andE₂ (extract_imag _ _ _ hi hj) r

#print axioms short_multiple
#print axioms extract_imag
#print axioms vanish_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
