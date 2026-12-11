import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredGammaCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMollifierCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripBoundaryInputs

/-! The original Mollifier and Gamma bounds reduce the ordinary strip's
horizontal input to an upper bound on its full Mellin polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripHorizontalInput

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_difference_one bounded_product_one_right)
open GaussianRootSchedule (binaryLength)
open RectangularGridIndex (last row)
open TwistChoiceSelection (parameters)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredGammaCap (indexed_gamma_cap)
open TwistThetaOrdinaryStoredMollifierCap (indexed_mollifier_cap)
open TwistThetaOrdinaryStoredResidual (storedResidual stored_residual_at)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime storedPolynomials)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRightGammaUniformWindow (frozenClockCap)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (height width)
open TwistThetaStripHorizontalBoundary (horizontalCap)
open TwistThetaStripNormalizationSchedule (stripHeight dampingDenominator)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem horizontal_payment (S g h : PTm n)
    (hS : Γ ⊢[PRAAx] le two S) (hg : Γ ⊢[PRAAx] le one g)
    (large : Γ ⊢[PRAAx] le (num 48) (pw S g)) :
    let t := pw S g
    let Y := stripHeight S g h
    Γ ⊢[PRAAx] le ((num 8*t*t*Y)*(S*S+num 3)+num 18*num 18) (horizontalCap S g h) := by
  intro t Y
  let U := (t*t)*(t*t)
  let V := U*Y
  have ht : Γ ⊢[PRAAx] le two t := le_trans (by ipra_le!) large
  have hY : Γ ⊢[PRAAx] le one Y := by
    have tail := pw_one_le (le_trans Common.one_le_two ht) (num 5)
    ipra_pos with [tail] using [Y, stripHeight, dampingDenominator]
  have base : Γ ⊢[PRAAx] le S t :=
    le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp (le_trans Common.one_le_two hS) hg)
  have tsq := sq_le_sq ht
  have scale₂ : Γ ⊢[PRAAx] le two (t*t) := le_trans (by ipra_le!) tsq
  have capacity : Γ ⊢[PRAAx] le (S*S+num 3) (two*(t*t)) := by
    have rest : Γ ⊢[PRAAx] le (num 3) (t*t) := le_trans (by ipra_le!) tsq
    exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (sq_le_sq base) rest)
  have product : Γ ⊢[PRAAx] le ((num 8*t*t*Y)*(S*S+num 3)) (num 16*V) :=
    le_congr (.eqRefl _) (by unfold V U; ipra_ring) (mul_le_mul_left (num 8*t*t*Y) capacity)
  have largeV : Γ ⊢[PRAAx] le two V := by
    have unitU : Γ ⊢[PRAAx] le two U := le_trans (by ipra_le!) (sq_le_sq scale₂)
    exact le_trans unitU (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left U hY))
  have gamma : Γ ⊢[PRAAx] le (num 18*num 18) (num 168*V) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 18*num 18) (num 168*two)) (mul_le_mul_left (num 168) largeV)
  have fourth : Γ ⊢[PRAAx] U ≐ pw t (num 4) := by
    unfold U
    ipra_pow_eq
  have read : Γ ⊢[PRAAx] num 16*V+num 168*V ≐ horizontalCap S g h := by
    change Γ ⊢[PRAAx] num 16*V+num 168*V ≐ (num 184*pw t (num 4))*Y
    have sum : Γ ⊢[PRAAx] num 16*V+num 168*V ≐ (num 184*U)*Y := by unfold V; ipra_ring
    exact sum.eqTrans (congrMul (congrMul (.eqRefl _) fourth) (.eqRefl Y))
  exact le_congr (.eqRefl _) read (add_le_add₂ product gamma)

set_option maxHeartbeats 1000000 in
/-- The horizontal conjunct of the finite strip certificate follows
from a full-polynomial bound at the actual encoded horizontal vertex. -/
theorem horizontal_input_of_unmarked (d q a g W s p₀ z h b i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (q*W) g h) b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let Y := stripHeight (q*W) g h
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let atEdge := (row (width b) i ≐ zero) ⋎ (row (width b) i ≐ height Y b)
    let point := gridPoint Y b i
    (Γ ⊢[PRAAx] atEdge ⟶ bounded (evaluate (storedPolynomials d t z Y C).1 point) (num 8*t*t*Y) one) →
    (Γ ⊢[PRAAx] atEdge ⟶ bounded (evaluate (storedResidual d t z Y C) point) (horizontalCap (q*W) g h) one) := by
  intro Y t C atEdge point full
  ipra_enter [edge] with [hq, hW, size, hg, large, hb, hi, clock₀, off, full]
  let E := lowerTime t Y
  let T := upperTime t Y
  let k := frozenClockCap (binaryLength (accuracyDenominator t)) Y E T z
  let Δ := atEdge :: Γ
  have ht : Δ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have hE : Δ ⊢[PRAAx] le one E := by ipra_le! using [E, lowerTime]
  have hT : Δ ⊢[PRAAx] le two T := by ipra_le! using [T, upperTime]
  have wide : Δ ⊢[PRAAx] le (radius Y) (T+one) := by ipra_le! using [T, upperTime]
  have plain := full.impE edge
  have mollifier : Δ ⊢[PRAAx] bounded (evaluate (storedPolynomials d t z Y C).2 point) C one :=
    indexed_mollifier_cap d q a g W s p₀ z Y b i E T k hq hW size large hE hT wide hb hi clock₀ off
  have gamma := indexed_gamma_cap t z Y C b i ht hb hi
  have product := bounded_product_one_right (le_refl one) plain mollifier
  have square := bounded_product_one_right (le_refl one) gamma gamma
  have residual := bounded_difference_one product square
  exact bound_congr (stored_residual_at d t z Y C point).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one (horizontal_payment (q*W) g h size hg large) residual)

#print axioms horizontal_input_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripHorizontalInput
