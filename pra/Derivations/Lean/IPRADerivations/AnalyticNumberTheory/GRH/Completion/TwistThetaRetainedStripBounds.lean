import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredGammaCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedGammaNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredMellinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredResidual

/-! Uniform residual bounds at every vertex of the retained strip.
The fixed width pays for the even Gamma integral as well as the odd
one, preserving the ordinary left and horizontal edge constants. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStripBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_difference_one bounded_product_one_right)
open GeneratedExponentTables (count)
open RectangularGridIndex (last)
open RetainedPrimitivePacket (conductor)
open TwistChoiceSelection (parameters)
open TwistThetaOrdinaryAbelAllHigh (width_head_guards)
open TwistThetaOrdinaryStoredGammaCap (indexed_gamma_cap_of_norm)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRetainedGammaNorm (compact_gamma_norm)
open TwistThetaRetainedPrimitiveData (thetaParity theta_parity_le_one)
open TwistThetaRetainedStoredMellinBounds (stored_mellin_bounds)
open TwistThetaRetainedStoredResidual (storedGamma storedResidual stored_residual_at)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (height width)
open TwistThetaStripHorizontalBoundary (horizontalCap)
open TwistThetaStripNormalizationSchedule (stripHeight damping_denominator_positive)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem indexed_gamma_cap (j t z Y C b i : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b))) :
    Γ ⊢[PRAAx] bounded (evaluate (storedGamma j t z Y C) (gridPoint Y b i)) (num 494) one := by
  have raw := indexed_gamma_cap_of_norm j t z Y C b i (num 493) ht hb hi hj
    (fun F W E T V p r w R B => compact_gamma_norm F W E T V j p z r w R B hj)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) raw

private theorem left_payment (S : PTm n) (hS : Γ ⊢[PRAAx] le (num 16) S) :
    let C := S*S+num 3
    Γ ⊢[PRAAx] le ((two*C+C)*C+num 494*num 494) (num 33*pw S (num 4)) := by
  intro C
  let F := (S*S)*(S*S)
  have large := sq_le_sq hS
  have rest : Γ ⊢[PRAAx] le (num 3) (S*S) := le_trans (by ipra_le!) large
  have capacity : Γ ⊢[PRAAx] le C (two*(S*S)) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add (le_refl _) rest)
  have product : Γ ⊢[PRAAx] le ((two*C+C)*C) (num 12*F) := by
    have bound := Common.mul_le_mul (Common.add_le_add (mul_le_mul_left two capacity) capacity) capacity
    exact le_congr (.eqRefl _) (by unfold F; ipra_ring) bound
  have square : Γ ⊢[PRAAx] le (num 494*num 494) (num 21*F) :=
    le_trans (by ipra_le!) (mul_le_mul_left (num 21) (sq_le_sq large))
  have payment : Γ ⊢[PRAAx] num 12*F+num 21*F ≐ num 33*pw S (num 4) := by
    have read : Γ ⊢[PRAAx] F ≐ pw S (num 4) := by unfold F; ipra_pow_eq
    exact (by ipra_ring : Γ ⊢[PRAAx] num 12*F+num 21*F ≐ num 33*F).eqTrans (congrMul (.eqRefl _) read)
  exact le_congr (.eqRefl _) payment (Common.add_le_add product square)

private theorem horizontal_payment (S g h : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hg : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] le (num 33*pw S (num 4)) (horizontalCap S g h) := by
  have grow := le_congr (pw_one S) (.eqRefl _) (pw_le_pw_exp hS hg)
  have height : Γ ⊢[PRAAx] le one (stripHeight S g h) := by
    ipra_pos with [damping_denominator_positive h, pw_one_le (pw_one_le hS g) (num 5)] using [stripHeight]
  exact le_congr (Common.mul_one_right _) (.eqRefl _)
    (Common.mul_le_mul (Common.mul_le_mul (by ipra_le!) (pw_le_pw (num 4) grow)) height)

set_option maxHeartbeats 800000 in
theorem residual_bounds (d Q o a g W s p₀ z h b i : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width Q g h) W)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (class7 : Γ ⊢[PRAAx] rem (succ d) (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (small : Γ ⊢[PRAAx] le (conductor Q o*succ d) (pw (Q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (Q*W) g h) b)))
    (bits : Γ ⊢[PRAAx] le (detectorBits (pw (Q*W) g)) s)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero) :
    let S := Q*W
    let t := pw S g
    let Y := stripHeight S g h
    let C := S*S+num 3
    let u := evaluate (storedResidual d Q o s t z Y C) (gridPoint Y b i)
    Γ ⊢[PRAAx] bounded u (num 33*pw S (num 4)) one ⋏ bounded u (horizontalCap S g h) one := by
  intro S t Y C u
  have hS := le_trans Common.one_le_two size
  have ht := pw_one_le hS g
  have large := (width_head_guards Q g W h hQ hg scheduled).andE₁
  have floor : Γ ⊢[PRAAx] le (num 16) S :=
    le_trans (le_congr (pw_numeral 2 4) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (by ipra_le!))) large
  ipra_rcases stored_mellin_bounds d Q o a g W s p₀ z h b i hQ ho hW size hg scheduled
    hd odd class7 cop small hb hi bits clock₀ off as ⟨plain, mobius⟩
  have gamma := indexed_gamma_cap (thetaParity Q o) t z Y C b i (theta_parity_le_one Q o) ht hb hi
  have product := bounded_product_one_right (le_refl one) plain mobius
  have square := bounded_product_one_right (le_refl one) gamma gamma
  have cap := bounded_radius_mono_one (left_payment S floor) (bounded_difference_one product square)
  have left := bound_congr (stored_residual_at d Q o s t z Y C (gridPoint Y b i)).eqSymm
    (.eqRefl _) (.eqRefl _) cap
  exact .andI left (bounded_radius_mono_one (horizontal_payment S g h hS hg) left)

#print axioms indexed_gamma_cap
#print axioms residual_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStripBounds
