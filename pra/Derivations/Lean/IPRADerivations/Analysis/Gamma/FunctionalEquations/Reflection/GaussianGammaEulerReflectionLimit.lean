import IPRADerivations.Analysis.Gamma.FunctionalEquations.Reflection.GaussianGammaEulerReflectionName
import IPRADerivations.Analysis.Gamma.EulerProducts.Approximants.GaussianGammaEulerApproximationName
import IPRADerivations.Analysis.Trigonometry.SineProducts.GaussianSineProductName

/-!
# Cofinal reflection of the original reciprocal Gamma names

A common numerical Euler cutoff serves both arguments and the literal
sine product. Comparing the original name observations at this cutoff
passes the finite paired Euler identity to the reciprocal Gamma names.
The identity is cleared and therefore applies even on the integer axis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGammaEulerReflectionLimit

open_ipra
open GaussianGammaEulerReflectionHead (negativeSquare denominator sineProduct)
open GaussianGammaEulerReflectionName (qPairF qPairData reciprocal_Euler_pair)
open GaussianGammaEulerApproximationName (cutoff_guards)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (qF qData)
open GaussianNamedSmallPerturbationTransport (budgetNumerator budgetDenominator denominator_positive)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same distance_symmetric)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at multiply_fast product_distance)
open GaussianNameRingLaws (multiply_sample_error equivalent_of_envelope)
open GaussianNameEquivalence (crossEquivalent cross_at)
open GaussianBalancedRadiusArithmetic (unit_monotone)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)
local notation "gneg" => ComplexLogarithmRemainder.neg
local notation "H" => GaussianGammaC7Name.nameF
local notation "D" => GaussianGammaC7Name.data
local notation "S" => GaussianSineProductName.nameF
local notation "V" => GaussianSineProductName.data
local notation "mu" => GaussianGammaC9Bound.majorant
local notation "a" => GaussianGammaPerturbationExponent.numerator

def cutoff (R p : PTm n) : PTm n :=
  GaussianGammaEulerApproximationName.cutoff p R+GaussianSineProductName.cutoff R p

theorem cutoff_bounds (R p : PTm n) :
    Γ ⊢[PRAAx] le (two*R) (cutoff R p) ⋏ (le (a R) (cutoff R p) ⋏
      (le (GaussianGammaEulerApproximationName.rate R*unit p) (cutoff R p) ⋏
       le (GaussianSineProductName.cutoff R p) (cutoff R p))) := by
  have h := cutoff_guards (Γ := Γ) p R
  have e : Γ ⊢[PRAAx] le (GaussianGammaEulerApproximationName.cutoff p R) (cutoff R p) := le_add_right _ _
  exact .andI (le_trans h.andE₁ e) (.andI (le_trans h.andE₂.andE₁ e)
    (.andI (le_trans (le_congr (mul_comm _ _) (mul_comm _ _)
      (mul_le_mul_right (GaussianGammaEulerApproximationName.rate R) (unit_monotone p (succ p) (le_succ_self p))))
      (le_trans h.andE₂.andE₂ e)) (le_add_left _ _)))

theorem opposite_source (z R B : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source (gneg z) R B :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (ComplexLogarithmRemainder.bounded_neg h.andE₂.andE₂))

theorem euler_source (z R B p : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] GaussianGammaEulerConvergence.source z R B (cutoff R p) :=
  let g := cutoff_bounds (Γ := Γ) R p; .andI h (.andI g.andE₁ g.andE₂.andE₁)

theorem cofinal_Q_error (z R B p q : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B)
    (hq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (ap2 qF q (qData z B (cutoff R p))) (ap2 H p (D z R B))
      (num 3) (unit p) := by
  have hs := euler_source z R B p h
  have um : Γ ⊢[PRAAx] le (unit p) (unit q) := unit_monotone p q hq
  have nh : Γ ⊢[PRAAx] le (GaussianGammaEulerApproximationName.rate R*unit p) (cutoff R p) := (cutoff_bounds R p).andE₂.andE₂.andE₁
  exact distance_radius_mono _ _ _ _ _ _
    (denominator_positive q p (cutoff R p) (GaussianGammaEulerConvergence.local_source z R B (cutoff R p) hs).andE₂.andE₁)
    (unit_positive p) (by
      ipra_le 𝔞 (unit q)*𝔞 (unit p)*sl nh + 𝔞 (cutoff R p)*𝔞 (unit p)*sl um using
        unfold budgetNumerator budgetDenominator GaussianGammaEulerApproximationName.rate; ipra_simps; ring)
    (GaussianGammaEulerConvergence.observation_error q p z R B (cutoff R p) hs)

theorem cofinal_Q_bound (z R B p q : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B)
    (hq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] bounded (ap2 qF q (qData z B (cutoff R p))) (mu R+num 3) one := by
  have u := unit_positive (Γ := Γ) p
  exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul one)
    (GaussianReconstructionRoots.norm_from_distance _ _ (num 3) one (mu R) one (le_refl one) (le_refl one)
      (distance_radius_mono _ _ _ _ (num 3) one u (le_refl one) (mul_le_mul_left (num 3) u) (cofinal_Q_error z R B p q h hq))
      (GaussianGammaC9Bound.reciprocal_sample_bound p z R B h))

def pairF : PR 2 := multiplyF H H
def pairData (z R B : PTm n) : PTm n := multiplyData H H (D z R B) (D (gneg z) R B)
def scaledF : PR 2 := multiplyF constantF S
def scaledData (z R B : PTm n) : PTm n := multiplyData constantF S (negativeSquare z B) (V z R B)

theorem fixed_product_error (z R B p : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (multiplyF H H) p (pairData z R B)) (denominator z B (cutoff R p))
      ((multiplyModulus H H (D z R B) (D (gneg z) R B)+one) +
       ((num 3*(mu R+num 3)+mu R*num 3)+two)) (unit p) := by
  let N := cutoff R p
  let Y := qData z B N
  let Z := qData (gneg z) B N
  let k := GaussianFastValueCut.exponent (multiplyModulus qF qF Y Z) p
  have hs := opposite_source z R B h
  have uq : Γ ⊢[PRAAx] le p k := le_add_right _ _
  have u := unit_positive (Γ := Γ) p
  exact distance_triangle_same _ _ (denominator z B N) _ _ _ u
    (multiply_sample_error H H (D z R B) (D (gneg z) R B) p
      (GaussianGammaC7Name.name_regular z R B h) (GaussianGammaC7Name.name_regular (gneg z) R B hs))
    (distance_triangle_same _ _ (denominator z B N) _ _ _ u
      (distance_symmetric _ _ _ _ u
        (product_distance _ _ _ _ _ _ _ _ _ u (cofinal_Q_error z R B p k h uq)
          (cofinal_Q_error (gneg z) R B p k hs uq) (cofinal_Q_bound (gneg z) R B p k hs uq)
          (GaussianGammaC9Bound.reciprocal_sample_bound p z R B h)))
      (distance_congr ((multiply_at qF qF Y Z p).eqTrans (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))
        (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_radius_mono _ (denominator z B N) _ _ two (unit p) (positive_product _ _ u u) u
          (le_of_eq_add (d := ConciseIPRA.PTm.zero) (by ipra_ring))
          (distance_congr (.eqRefl _) (constant_at p (denominator z B N)) (.eqRefl _) (.eqRefl _)
            (cross_at _ _ _ _ p p (reciprocal_Euler_pair z B N h.andE₂.andE₁
              (GaussianGammaEulerConvergence.local_source z R B N (euler_source z R B p h)).andE₂.andE₁))))))

theorem coefficient_norm (z R B : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] bounded (negativeSquare z B) (R*R) one := by
  have disk := GaussianGammaEulerHead.fraction_disk z R B h.andE₂.andE₁ h.andE₂.andE₂
  exact bounded_negative _ _ one (le_refl _)
    (bound_congr (.eqRefl _) (.eqRefl _) (one_mul one) (bounded_product _ _ _ _ _ _ (le_refl _) (le_refl _) disk disk))

theorem fixed_scaled_error (z R B p : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] distanceBounded (ap2 scaledF p (scaledData z R B)) (denominator z B (cutoff R p))
      ((multiplyModulus constantF S (negativeSquare z B) (V z R B)+one)+R*R) (unit p) := by
  let c := negativeSquare z B
  let d := sineProduct z B (cutoff R p)
  let v := ap2 S p (V z R B)
  have up := unit_positive (Γ := Γ) p
  exact distance_triangle_same _ (qmul c v) (qmul c d) _ _ _ up
    (distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_congr (constant_at p c) (.eqRefl _)) (.eqRefl _) (.eqRefl _)
      (multiply_sample_error constantF S c (V z R B) p (constant_regular c) (GaussianSineProductName.name_regular z R B h.andE₂.andE₁ h.andE₂.andE₂)))
    (bound_congr (GaussianRationalRoundedPower.multiplication_difference c v d).eqSymm (.eqRefl _) (.eqRefl _)
      (bound_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (R*R)*one ≐ R*R) (one_mul (unit p))
        (bounded_product c (qsub v d) (R*R) one one (unit p) (le_refl _) up (coefficient_norm z R B h)
          (distance_symmetric d v one (unit p) up
            (GaussianSineProductName.cofinal_error z R B p (cutoff R p) h.andE₂.andE₁ h.andE₂.andE₂ (cutoff_bounds R p).andE₂.andE₂.andE₂)))))

def envelope (z R B : PTm n) : PTm n :=
  ((multiplyModulus H H (D z R B) (D (gneg z) R B)+one) +
    ((num 3*(mu R+num 3)+mu R*num 3)+two)) +
    ((multiplyModulus constantF S (negativeSquare z B) (V z R B)+one)+R*R)

ipra_subst pairData

ipra_subst scaledData [GaussianGammaEulerReflectionHead.negativeSquare, GaussianSineProductName.data]

ipra_subst envelope [GaussianGammaEulerReflectionHead.negativeSquare, GaussianSineProductName.data]

theorem original_reciprocal_reflection_product (z R B : PTm n)
    (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] crossEquivalent pairF scaledF (pairData z R B) (scaledData z R B) := by
  apply equivalent_of_envelope pairF scaledF (pairData z R B) (scaledData z R B) (envelope z R B)
    (multiply_fast _ _ _ _ (GaussianGammaC7Name.name_regular z R B h) (GaussianGammaC7Name.name_regular (gneg z) R B (opposite_source z R B h)))
    (multiply_fast _ _ _ _ (constant_regular _) (GaussianSineProductName.name_regular z R B h.andE₂.andE₁ h.andE₂.andE₂))
  refine .allI ?_
  have h' : Γ.map Fm.shift ⊢[PRAAx] GaussianGammaCanonicalExponent.source (Syn.shift z) (Syn.shift R) (Syn.shift B) := by
    simpa only [Syn.shift,Fm.shift,GaussianGammaCanonicalExponent.subst_source] using h.shift
  change Γ.map Fm.shift ⊢[PRAAx] distanceBounded
    (ap2 pairF (var 0) (Syn.shift (pairData z R B))) (ap2 scaledF (var 0) (Syn.shift (scaledData z R B)))
    (Syn.shift (envelope z R B)) (unit (var 0))
  simp only [Syn.shift,subst_pairData,subst_scaledData,subst_envelope]
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive (var 0))
    (fixed_product_error _ _ _ (var 0) h') (distance_symmetric _ _ _ _ (unit_positive (var 0)) (fixed_scaled_error _ _ _ (var 0) h'))

theorem actual_original_reciprocal_Gamma_reflection_product_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (GaussianGammaCanonicalExponent.source (var 0) (var 1) (var 2) ⟶
        crossEquivalent pairF scaledF (pairData (var 0) (var 1) (var 2)) (scaledData (var 0) (var 1) (var 2))) :=
  closeUniv 3 (.impI (original_reciprocal_reflection_product _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianGammaEulerReflectionLimit
