import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeWidthBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPhaseTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelMass
import IPRADerivations.Analysis.Gamma.EulerProducts.LogGamma.Convergence.Intervals.GaussianLogGammaEulerResidualIntervalMajorant

/-! The actual later native phase observations on the whole finite time grid.
The tail retains time decay when transporting the uncontracted coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianLogGammaEulerResidualIntervalMajorant (fraction_add)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr)
open RetainedCharacterDyadicRadius (phaseClock)
open GeneratedExponentTables (count)
open TwistChoiceSelection (parameters)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError selected_phase_terms)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaNativeWidthBound (nativeWidthRefinement unmarked_native_retained_refinement_le)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPhasePrecision (phasePrecision phase_radius_paid)
open TwistThetaPhaseTransfer (theta_phase_transfer_at_time)
open TwistThetaPrimitiveCatalogueWidth (selectorData selector)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaTailIntegrand (theta_bound)
open TwistThetaTailQuadrature (tailGrid tailNormBounds tail_grid_of_norm_bounds)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem theta_bound_of_phase (f g : PTm 2) (N d U V j p x y z C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le j one) (room : Γ ⊢[PRAAx] le C D)
    (coef : Γ ⊢[PRAAx] unitAmplitudes g N y)
    (phase : Γ ⊢[PRAAx] termsDistance f g N x y C D) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z) (num 4*(V*V)) (U*U) := by
  let A := two*(V*V)
  let B := U*U
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hU] using [B]
  have shift := theta_phase_transfer_at_time f g N d U V j p x y z C D hN hU hV hD hj phase
  have near : Γ ⊢[PRAAx] distanceBounded
      (thetaSum f N d U V j p x z) (thetaSum g N d U V j p y z) A B :=
    distance_radius_mono _ _ _ _ _ _ (by ipra_pos with [hB, hD] using [B]) hB
      (le_congr (by unfold A B; ipra_ring) (by unfold A B; ipra_ring) (mul_le_mul_left (A*B) room)) shift
  exact bound_congr (.eqRefl _) (by unfold A; ipra_ring) (.eqRefl _)
    (norm_from_distance_same hB near (theta_bound g N d U V j p y z hN hU hV hj coef))

/-- The actual finite tail at any later native character clock, with the
original Gaussian weights and arbitrary coefficient cutoff. -/
theorem tail_grid_of_phase (f g : PTm 2) (M N i V j p x y z H C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le j one) (room : Γ ⊢[PRAAx] le C D)
    (coef : Γ ⊢[PRAAx] unitAmplitudes g N y) (phase : Γ ⊢[PRAAx] termsDistance f g N x y C D) :
    Γ ⊢[PRAAx] rationalLE (tailGrid f M N i V j p x z H) (fraction one two) := by
  have bounds : Γ ⊢[PRAAx] tailNormBounds f M N i V j p x z (num 4) := by
    unfold tailNormBounds
    ipra_enter [_hi] with [hN, hV, hD, hj, room, coef, phase] using [subst_unitAmplitudes, subst_termsDistance]
    let U := num 16*Syn.shift V+var 0
    have hU : lt (var 0) (Syn.shift M) :: Γ.map Fm.shift ⊢[PRAAx] le one U := by
      exact le_trans (Common.one_le_mul (num 16) (Syn.shift V) (by ipra_pos) hV) (le_add_right _ _)
    exact theta_bound_of_phase f g (Syn.shift N) (succ (Syn.shift i)) U (Syn.shift V) (Syn.shift j)
      (Syn.shift p) (Syn.shift x) (Syn.shift y) (Syn.shift z) (Syn.shift C) (Syn.shift D)
      hN hU hV hD hj room coef phase
  have read : Γ ⊢[PRAAx] fraction (num 4) (num 8) ≐ fraction one two :=
    (fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans
      (fraction_rescale one two (num 4) Common.one_le_two (by ipra_pos))
  exact rationalLE_congr (.eqRefl _) read (tail_grid_of_norm_bounds f M N i V j p x z H (num 4) hV hH bounds)

/-- The native tail paired with the compact native refinement. Both use
step `1/(T K R)` and the same coefficient prefix and Gaussian clock. -/
def nativeWidthTail (i o q k W c s L M R p z H : PTm n) : PTm n :=
  let T := pw (q*W) k
  let N := coefficientCutoff T
  let V := T*meshFactor T N*R
  let j := thetaParity q o
  let x := nativeData q o c s
  add (tailGrid rawCharacterBody M (N+L) i V j p x z H)
    (tailGrid rawMobiusCharacterBody M (N+L) i V j p x z H)

theorem native_width_tail_upper (i o q k W c s L M R p z H S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hT : Γ ⊢[PRAAx] le one (pw (q*W) k)) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (shorter : Γ ⊢[PRAAx] le (pw (q*W) k) S) (phase : Γ ⊢[PRAAx] le (phasePrecision S) s)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] rationalLE (nativeWidthTail i o q k W c s L M R p z H) (fraction one one) := by
  let T := pw (q*W) k
  let N := coefficientCutoff T
  let V := T*meshFactor T N*R
  let j := thetaParity q o
  let x := nativeData q o c s
  let y := data q o s
  have hN : Γ ⊢[PRAAx] le one (N+L) := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hV : Γ ⊢[PRAAx] le one V := by
    ipra_pos with [hT, hR, mesh_factor_positive T N hT] using [V]
  have lateRadius := phase_radius_paid one S s (le_trans hT shorter) phase
  have room : Γ ⊢[PRAAx] le rowError (unit s) := by ipra_le! with [lateRadius]
  have hj := theta_parity_le_one q o (Γ := Γ)
  have hd := unit_positive (Γ := Γ) s
  ipra_rcases (selected_amplitudes q o s (N+L) (Common.pos_of_one_le hq) ho) as ⟨coef₁, coef₂⟩
  ipra_rcases (selected_phase_terms q o c s (N+L) (Common.pos_of_one_le hq) ho late) as ⟨near₁, near₂⟩
  have first := tail_grid_of_phase rawCharacterBody characterBody M (N+L) i V j p x y z H rowError (unit s)
    hN hV hH hd hj room coef₁ near₁
  have second := tail_grid_of_phase rawMobiusCharacterBody mobiusCharacterBody M (N+L) i V j p x y z H rowError (unit s)
    hN hV hH hd hj room coef₂ near₂
  have read := (fraction_add one two one two (Γ := Γ) Common.one_le_two Common.one_le_two).eqTrans
    ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans
      (fraction_rescale one one (num 4) (le_refl one) (by ipra_pos)))
  exact rationalLE_congr (.eqRefl _) read (add_monotone _ _ _ _ first second)

private theorem native_reserve (A : PTm n) (hA : Γ ⊢[PRAAx] le (num 4) A) :
    Γ ⊢[PRAAx] rationalLE (add (add (fraction A two) (fraction one (num 32))) (fraction one one))
      (fraction A one) := by
  have h₂ : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have h₃₂ : Γ ⊢[PRAAx] le one (num 32) := by ipra_pos
  have h₆₄ : Γ ⊢[PRAAx] le one (two*num 32) := by ipra_pos
  have lower := fraction_add A two one (num 32) h₂ h₃₂
  have combine := (add_congr lower (.eqRefl (fraction one one))).eqTrans
    (fraction_add (A*num 32+one*two) (two*num 32) one one h₆₄ (le_refl one))
  exact rationalLE_congr combine.eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ (by ipra_pos) (le_refl one) (by ipra_le! with [hA]))

/-- At every unmarked width the two later native series stay under the
detector threshold on the complete finite time grid. -/
theorem unmarked_native_extended_le (i o q a k W c s p₀ p z L M R H S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le two W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (shorter : Γ ⊢[PRAAx] le (pw (q*W) k) S) (phase : Γ ⊢[PRAAx] le (phasePrecision S) s)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p₀ z)) ≐ zero) :
    Γ ⊢[PRAAx] rationalLE (add (nativeWidthRefinement i o q k W c s L R p z H)
      (nativeWidthTail i o q k W c s L M R p z H)) (fraction ((q*W)*(q*W)) one) := by
  have compact := unmarked_native_retained_refinement_le i o q a k W c s p₀ p z L R H S
    hq (le_trans Common.one_le_two hW) large ho hR hH clock₀ clock shorter phase late off
  have tail := native_width_tail_upper i o q k W c s L M R p z H S hq ho
    (le_trans (by ipra_pos) large) hR hH shorter phase late
  have wide : Γ ⊢[PRAAx] le two (q*W) :=
    le_congr (one_mul two) (.eqRefl _) (Common.mul_le_mul hq hW)
  have scale : Γ ⊢[PRAAx] le (num 4) ((q*W)*(q*W)) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul wide wide)
  exact transitive (add_monotone _ _ _ _ compact tail) (native_reserve _ scale)

#print axioms tail_grid_of_phase
#print axioms unmarked_native_extended_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeTail
