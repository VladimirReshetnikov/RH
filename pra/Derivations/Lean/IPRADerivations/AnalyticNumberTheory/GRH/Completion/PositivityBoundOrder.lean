import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterTest
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Order steps on rational codes for the one-sided bound from positivity

`RationalValueBounds.upper a b A B` is the cleared inequality `a ≤ b + A/B` between rational codes
(numerators signed, denominators positive by storage). `z` is any code of zero
(`represents z 0 1`; for `z = fstT qzero` this is `RationalGaussianRealPart.real_zero_represents`).
`numerator c` is the natural numerator of a nonnegative code (`sign c`).

* `upper_of_sign`: `a ≥ 0` gives `0 ≤ a + 0/1`;
* `upper_add_nonneg`: `p ≥ 0` gives `y ≤ (y + p) + 0/1`;
* `upper_divide`: **division by a positive real.** If `0 ≤ f·c + A/B`, `c ≥ 0` and `c ≥ ll/ld` with
  `ll ≥ 1` (in the cleared form `ll·den c ≤ ld·num c` of `RealClusterTest.axis_real_lower`), then
  `0 ≤ f + (A·ld)/(B·ll)`;
* `upper_move`: `0 ≤ (t − s) + N/D` gives `s ≤ t + N/D`;
* `upper_scale`: **multiplication by a nonnegative real with an upper bound.** If `s ≤ 0 + N/D`,
  `h ≥ 0` and `h ≤ 0 + A/E`, then `s·h ≤ 0 + (N·A)/(D·E)`.

All are proved through signed representations (`RationalRepresentedUpper.to_signed`,
`from_signed`): no canonicality of a code is used.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundOrder

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper)
open RationalArithmetic (represents)
open RationalRepresentedUpper (to_signed from_signed)
open GaussianRationalHorner (positive_product)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open RealClusterSign (zle_witness)
open PolynomialBisection (zle_scale_cancel)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The witness of a natural inequality, as an opaque term. -/
theorem le_witness {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : ∃ t : PTm n, 𝔞 a + 𝔞 t = 𝔞 b := by
  refine ⟨monus b a, ?_⟩
  have e := natEq (eq_add_of_le h)
  simp only [Q.mk_add, map_add] at e
  exact e.symm

/-- `a ≥ 0` gives `0 ≤ a + 0/1`. -/
theorem upper_of_sign (z a : PTm n) (hz : Γ ⊢[PRAAx] represents z (ZT.ofNat zero) one)
    (ha : Γ ⊢[PRAAx] sign a) : Γ ⊢[PRAAx] upper z a zero one := by
  refine from_signed z a (ZT.ofNat zero) (ZT.ofNat (numerator a)) one (denominatorOf a) zero one
    (le_refl one) (RationalArgmin.denominator_positive a) hz (natural_representation a ha) ?_
  apply zle_of_toZ (numerator a)
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right]
  ipra_simps
  ring

/-- `p ≥ 0` gives `y ≤ (y + p) + 0/1`. -/
theorem upper_add_nonneg (y p : PTm n) (hp : Γ ⊢[PRAAx] sign p) :
    Γ ⊢[PRAAx] upper y (RationalArithmetic.add y p) zero one := by
  refine from_signed y (RationalArithmetic.add y p) (numeratorOf y)
    (numeratorOf y * ZT.ofNat (denominatorOf p) + ZT.ofNat (numerator p) * ZT.ofNat (denominatorOf y))
    (denominatorOf y) (denominatorOf y * denominatorOf p) zero one
    (RationalArgmin.denominator_positive y)
    (positive_product _ _ (RationalArgmin.denominator_positive y)
      (RationalArgmin.denominator_positive p))
    (RationalRepresentations.represents_self y)
    (RationalRepresentations.represents_add y p _ _ _ _ (RationalRepresentations.represents_self y)
      (natural_representation p hp)) ?_
  apply zle_of_toZ (numerator p * denominatorOf y * denominatorOf y)
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right]
  ipra_simps
  ring

/-- **Division by a positive real.** `0 ≤ f·c + A/B`, `c ≥ 0`, `c ≥ ll/ld`, `ll ≥ 1` give
`0 ≤ f + (A·ld)/(B·ll)`. -/
theorem upper_divide (z f c0 A B ll ld : PTm n)
    (hz : Γ ⊢[PRAAx] represents z (ZT.ofNat zero) one) (hll : Γ ⊢[PRAAx] le one ll)
    (hc : Γ ⊢[PRAAx] sign c0)
    (low : Γ ⊢[PRAAx] le (ll * denominatorOf c0) (ld * numerator c0))
    (h : Γ ⊢[PRAAx] upper z (RationalArithmetic.multiply f c0) A B) :
    Γ ⊢[PRAAx] upper z f (A*ld) (B*ll) := by
  have hcn : Γ ⊢[PRAAx] le one (numerator c0) :=
    GaussianFieldTactics.pos_right_of_pos_mul
      (le_trans (positive_product _ _ hll (RationalArgmin.denominator_positive c0)) low)
  obtain ⟨t1, e1⟩ := zle_witness (to_signed z (RationalArithmetic.multiply f c0) (ZT.ofNat zero)
    (numeratorOf f * ZT.ofNat (numerator c0)) one (denominatorOf f * denominatorOf c0) A B hz
    (RationalRepresentations.represents_multiply f c0 _ _ _ _
      (RationalRepresentations.represents_self f) (natural_representation c0 hc)) h)
  obtain ⟨s, es⟩ := le_witness low
  refine from_signed z f (ZT.ofNat zero) (numeratorOf f) one (denominatorOf f) (A*ld) (B*ll)
    (le_refl one) (RationalArgmin.denominator_positive f) hz
    (RationalRepresentations.represents_self f) ?_
  apply zle_scale_cancel (c := numerator c0) hcn
  apply zle_of_toZ (ll*t1 + A*denominatorOf f*s)
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right] at e1 ⊢
  ipra_simps
  linear_combination 𝔞 ll * e1 + (𝔞 A * 𝔞 (denominatorOf f)) * es

/-- `0 ≤ (t − s) + N/D` gives `s ≤ t + N/D`. -/
theorem upper_move (z s t N D : PTm n)
    (hz : Γ ⊢[PRAAx] represents z (ZT.ofNat zero) one)
    (h : Γ ⊢[PRAAx] upper z (RationalArithmetic.add t (RationalArithmetic.negative s)) N D) :
    Γ ⊢[PRAAx] upper s t N D := by
  obtain ⟨t1, e1⟩ := zle_witness (to_signed z
    (RationalArithmetic.add t (RationalArithmetic.negative s)) (ZT.ofNat zero)
    (numeratorOf t * ZT.ofNat (denominatorOf s) + (-numeratorOf s) * ZT.ofNat (denominatorOf t))
    one (denominatorOf t * denominatorOf s) N D hz
    (RationalRepresentations.represents_add t (RationalArithmetic.negative s) _ _ _ _
      (RationalRepresentations.represents_self t) (RationalArithmetic.negative_value s)) h)
  refine from_signed s t (numeratorOf s) (numeratorOf t) (denominatorOf s) (denominatorOf t) N D
    (RationalArgmin.denominator_positive s) (RationalArgmin.denominator_positive t)
    (RationalRepresentations.represents_self s) (RationalRepresentations.represents_self t) ?_
  apply zle_of_toZ t1
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right] at e1 ⊢
  ipra_simps
  linear_combination e1

/-- **Multiplication by a nonnegative real with an upper bound.** `s ≤ 0 + N/D`, `h ≥ 0`,
`h ≤ 0 + A/E` give `s·h ≤ 0 + (N·A)/(D·E)`. -/
theorem upper_scale (z s h0 N D A E : PTm n)
    (hz : Γ ⊢[PRAAx] represents z (ZT.ofNat zero) one) (hh : Γ ⊢[PRAAx] sign h0)
    (hs : Γ ⊢[PRAAx] upper s z N D) (hb : Γ ⊢[PRAAx] upper h0 z A E) :
    Γ ⊢[PRAAx] upper (RationalArithmetic.multiply s h0) z (N*A) (D*E) := by
  obtain ⟨t1, e1⟩ := zle_witness (to_signed s z (numeratorOf s) (ZT.ofNat zero) (denominatorOf s)
    one N D (RationalRepresentations.represents_self s) hz hs)
  obtain ⟨t2, e2⟩ := zle_witness (to_signed h0 z (ZT.ofNat (numerator h0)) (ZT.ofNat zero)
    (denominatorOf h0) one A E (natural_representation h0 hh) hz hb)
  refine from_signed (RationalArithmetic.multiply s h0) z
    (numeratorOf s * ZT.ofNat (numerator h0)) (ZT.ofNat zero)
    (denominatorOf s * denominatorOf h0) one (N*A) (D*E)
    (positive_product _ _ (RationalArgmin.denominator_positive s)
      (RationalArgmin.denominator_positive h0))
    (le_refl one)
    (RationalRepresentations.represents_multiply s h0 _ _ _ _
      (RationalRepresentations.represents_self s) (natural_representation h0 hh)) hz ?_
  apply zle_of_toZ (N*denominatorOf s*t2 + t1*numerator h0*E)
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right] at e1 e2 ⊢
  ipra_simps
  linear_combination (𝔞 (numerator h0) * 𝔞 E) * e1 + (𝔞 N * 𝔞 (denominatorOf s)) * e2

#print axioms upper_of_sign
#print axioms upper_add_nonneg
#print axioms upper_divide
#print axioms upper_move
#print axioms upper_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundOrder
