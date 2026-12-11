import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryScheduledHorizontal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripRightInput

/-! The checked right and horizontal bounds leave only a plain prefix
estimate at left vertices of the original finite strip. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryBoundaryFromPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_difference_one bounded_product_one_right)
open RectangularGridIndex (column last)
open TwistChoiceSelection (parameters)
open TwistThetaOrdinaryScheduledHorizontal (horizontal_input_at_scheduled_width)
open TwistThetaOrdinaryStoredGammaCap (indexed_gamma_cap)
open TwistThetaOrdinaryStoredMellinBounds (storedPlainPrefix stored_mellin_bounds_of_prefix)
open TwistThetaOrdinaryStoredResidual (storedResidual stored_residual_at)
open TwistThetaOrdinaryStripRightInput (right_input_of_unmarked)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaStripBoundaryInputs (edgeInputsAt gridPoint)
open TwistThetaStripGrid (height width)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_payment (S : PTm n) (hS : Γ ⊢[PRAAx] le two S) :
    let C := S*S+num 3
    Γ ⊢[PRAAx] le ((two*C+C)*C+num 18*num 18) (num 33*pw S (num 4)) := by
  intro C
  let F := (S*S)*(S*S)
  have large := sq_le_sq hS
  have rest : Γ ⊢[PRAAx] le (num 3) (S*S) := le_trans (by ipra_le!) large
  have capacity : Γ ⊢[PRAAx] le C (two*(S*S)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_refl _) rest)
  have product : Γ ⊢[PRAAx] le ((two*C+C)*C) (num 12*F) := by
    have bound := Common.mul_le_mul (add_le_add₂ (mul_le_mul_left two capacity) capacity) capacity
    exact le_congr (.eqRefl _) (by unfold F; ipra_ring) bound
  have square : Γ ⊢[PRAAx] le (num 18*num 18) (num 21*F) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 18*num 18) (num 21*((two*two)*(two*two))))
      (mul_le_mul_left (num 21) (sq_le_sq large))
  have read : Γ ⊢[PRAAx] F ≐ pw S (num 4) := by unfold F; ipra_pow_eq
  have payment : Γ ⊢[PRAAx] num 12*F+num 21*F ≐ num 33*pw S (num 4) :=
    (by ipra_ring : Γ ⊢[PRAAx] num 12*F+num 21*F ≐ num 33*F).eqTrans (congrMul (.eqRefl _) read)
  exact le_congr (.eqRefl _) payment (add_le_add₂ product square)

set_option maxHeartbeats 900000 in
/-- At every indexed vertex the ordinary boundary certificate follows
from the original unmarked test and a bound on the plain prefix on the
left side. The right and horizontal conjuncts use their checked inputs. -/
theorem edge_inputs_of_left_prefix (d q a g W s p₀ z h b i : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (q*W) g h) b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let Y := stripHeight (q*W) g h
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    (Γ ⊢[PRAAx] (column (width b) i ≐ zero) ⟶
      bounded (evaluate (storedPlainPrefix d t z Y C) (gridPoint Y b i)) (two*C) one) →
    (Γ ⊢[PRAAx] edgeInputsAt (storedResidual d t z Y C) (q*W) g h b (num 33) (num 26) i) := by
  intro Y t C prefixCap
  unfold edgeInputsAt
  ipra_split
  · ipra_enter [left] with [hq, hW, size, large, hb, hi, clock₀, off, prefixCap]
    let Δ := (column (width b) i ≐ zero) :: Γ
    let point := gridPoint Y b i
    ipra_rcases (stored_mellin_bounds_of_prefix d q a g W s p₀ z Y b i (two*C)
      hq hW size large hb hi clock₀ off (prefixCap.impE left)) as ⟨plain, mobius⟩
    have ht : Δ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
    have gamma := indexed_gamma_cap t z Y C b i ht hb hi
    have product := bounded_product_one_right (le_refl one) plain mobius
    have square := bounded_product_one_right (le_refl one) gamma gamma
    have residual := bounded_difference_one product square
    exact bound_congr (stored_residual_at d t z Y C point).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (left_payment (q*W) size) residual)
  · ipra_split
    · exact right_input_of_unmarked d q a g W s p₀ z h b i hd odd hq hW size large hb hi clock₀ off
    · exact horizontal_input_at_scheduled_width d q a g W s p₀ z h b i hq hW size hg large scheduled hb hi clock₀ off

#print axioms edge_inputs_of_left_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryBoundaryFromPrefix
