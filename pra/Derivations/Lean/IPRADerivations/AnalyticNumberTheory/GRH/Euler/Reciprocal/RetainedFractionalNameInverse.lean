import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedMobiusRightStripLower
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalNameAgreement

/-! The retained fractional Dirichlet name admits an actual reciprocal
at every rational real part strictly above one. This witness is
independent of both the imaginary coordinate and any report grid. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedFractionalNameInverse

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RawCharacterFractionalLogName (source tailIndex observationClock characterClock nameF data sample_at)
open RawCharacterFractionalLogTail (stage)
open RetainedMobiusRightStripLower (denominatorLinear finite_head_linear)
open RetainedMobiusCutoffInverse (rootClock precision pays_floor)
open GaussianDyadicHyperbolaTail (threshold)
open RawCharacterDyadicRate (gap)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem denominator_positive (R : PTm n) : Γ ⊢[PRAAx] le one (denominatorLinear R) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  exact positive_product _ _ h4 (positive_product _ _ h4 (le_trans Common.one_le_two (le_add_right two _)))

/-- Any observation that pays twice the finite-head denominator has
the stated lower norm, with the original ordinal and ordinate. -/
theorem sample_lower (s q o a b u v den R : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den) (hR : Γ ⊢[PRAAx] le one R)
    (hg : Γ ⊢[PRAAx] gap R a b) (hs : Γ ⊢[PRAAx] le (two*denominatorLinear R) (unit s)) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (data q o a b u v den zero)) one (two*denominatorLinear R) := by
  let B := denominatorLinear R
  let N := stage (tailIndex s zero b) zero b
  let X := N+threshold R two two
  let g := observationClock s zero b
  let p := g+(precision X+num 7)
  let c := characterClock g+phasePrecisionFloor p
  let K := rootClock X g p a b u v den
  let P := shortPrefix X q o c K p a b u v den
  let value := ap2 nameF s (data q o a b u v den zero)
  have hq := h.andE₁
  have ho := h.andE₂.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₂
  have h552 : Γ ⊢[PRAAx] le (num 552) c := le_trans (le_add_right _ _) (le_add_right _ _)
  have h7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) (le_add_left _ _)
  have headBound : Γ ⊢[PRAAx] lower P one B := finite_head_linear q o c X g p a b u v den R hq ho hR hg
    hb hd (le_add_left _ _) (le_add_left _ _) h552 (le_trans (le_add_right _ _) (le_add_left _ _)) h7
  have near : Γ ⊢[PRAAx] distanceBounded P value one (unit s) :=
    distance_congr (.eqRefl _) (sample_at s q o a b u v den zero).eqSymm (.eqRefl _) (.eqRefl _)
      (RawCharacterFractionalNameAgreement.prefix_against_name s X q o c K p a b u v den h
        (.andI hq (.andI ho (.andI h552 (.andI h7 hd)))) (le_add_right _ _) (le_add_right _ _)
        (pays_floor _ _ _ _ _ _ _ _) (le_add_right _ _))
  have hB := denominator_positive (Γ := Γ) R
  have step := distance_radius_mono_den (positive_product _ _ Common.one_le_two hB) hs near
  exact lower_after_relative_error P value one B one hB (le_refl one) headBound
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _) step)

/-- An independently clocked original finite prefix inherits a positive
floor as soon as its explicit cutoff and clocks meet the Cauchy schedule.
The root clock of this prefix is an arbitrary later clock. -/
theorem cofinal_prefix_lower (s M q o c K p a b u v den R : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den) (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hs : Γ ⊢[PRAAx] le (two*(two*denominatorLinear R)) (unit s))
    (hraw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p) :
    Γ ⊢[PRAAx] lower (shortPrefix M q o c K p a b u v den) one (two*(two*denominatorLinear R)) := by
  let B := two*denominatorLinear R
  let V := ap2 nameF s (data q o a b u v den zero)
  let P := shortPrefix M q o c K p a b u v den
  have hB := positive_product _ _ (Common.one_le_two (Γ := Γ)) (denominator_positive R)
  have guard := le_trans (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B Common.one_le_two)) hs
  have lowerV := sample_lower s q o a b u v den R h hR hg guard
  have near : Γ ⊢[PRAAx] distanceBounded P V one (unit s) :=
    distance_congr (.eqRefl _) (sample_at s q o a b u v den zero).eqSymm (.eqRefl _) (.eqRefl _)
      (RawCharacterFractionalNameAgreement.prefix_against_name s M q o c K p a b u v den h hraw hM hC hK hP)
  have back := distance_symmetric _ _ _ _ (unit_positive s) near
  have step := distance_radius_mono_den (positive_product _ _ Common.one_le_two hB) hs back
  exact lower_after_relative_error V P one B one hB (le_refl one) lowerV
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _) step)

/-- A reciprocal witness for the *actual* name. Its anchor uses
the standard binary length of the doubled lower-bound denominator. -/
def witness (R : PTm n) := binaryLength (two*denominatorLinear R)

theorem reciprocal_input_at_rate (q o a b u v den R : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den) (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.input nameF (witness R) (data q o a b u v den zero) := by
  let t := witness R
  let s := GaussianNameReciprocal.anchor t
  let x := data q o a b u v den zero
  let B := two*denominatorLinear R
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ Common.one_le_two (denominator_positive R)
  have pay : Γ ⊢[PRAAx] le B (unit t) := (binary_length_correct _).andE₁
  have sample := sample_lower s q o a b u v den R h hR hg (le_trans pay (GaussianExponentialReference.unit_monotone (le_add_right t two)))
  have apart : Γ ⊢[PRAAx] GaussianNameReciprocal.apart nameF t x :=
    PrincipalRawPoleSample.lower_weaken _ one (unit t) one B (unit_positive t) hB (mul_le_mul_left one pay) sample
  exact .andI (RawCharacterFractionalLogName.name_pointCN q o a b u v den zero h) apart

/-- Every rational point strictly to the right of one admits a computed
reciprocal witness, including unreduced inputs and arbitrary ordinates. -/
theorem reciprocal_input (q o a b u v den : PTm n) (h : Γ ⊢[PRAAx] source q o a b den) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.input nameF (witness b) (data q o a b u v den zero) := by
  have ha := h.andE₂.andE₂.andE₂.andE₁
  apply reciprocal_input_at_rate q o a b u v den b h h.andE₂.andE₂.andE₁
  exact .andI (le_of_lt ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))

/-- Multiplying the retained name by its scheduled reciprocal gives
the constant-one name in iPRA's cross-equivalence relation. -/
theorem product_one (q o a b u v den : PTm n) (h : Γ ⊢[PRAAx] source q o a b den) :
    let x := data q o a b u v den zero
    let f := GaussianNameReciprocal.nameF nameF
    Γ ⊢[PRAAx] GaussianNameEquivalence.crossEquivalent (GaussianNameArithmetic.multiplyF nameF f) GaussianNameRingLaws.oneF
      (GaussianNameArithmetic.multiplyData nameF f x (GaussianNameReciprocal.nameData (witness b) x)) x := by
  have inv := reciprocal_input q o a b u v den h
  exact GaussianNameReciprocal.product_one _ _ _ inv.andE₁ inv.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedFractionalNameInverse
