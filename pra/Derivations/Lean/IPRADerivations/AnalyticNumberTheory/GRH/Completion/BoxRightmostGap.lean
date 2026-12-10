import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterRightmost

/-!
# The distance of two Gaussian rationals from below by one coordinate

A Gaussian rational `q` is a pair of rational codes, `fstT q` its real part and `sndT q` its
imaginary part. For a rational code `c` with numerator `p − n` and denominator `d`:

* `gapAbove c e F`: `c ≥ e/F` (cleared: `e·d + F·n ≤ F·p`);
* `gapAbs c e F`: `|c| ≥ e/F` (cleared: `e·d ≤ F·|p − n|`);
* `sizeWithin c H S`: `|c| ≤ H/S` (cleared: `S·|p − n| ≤ H·d`).

Results on codes:

* `gap_abs_of_above`: `c ≥ e/F` gives `|c| ≥ e/F`.
* `gap_above_mono`: `u ≤ v` and `u ≥ e/F` give `v ≥ e/F`.
* `abs_scale_of_eq`, `gap_abs_congr`, `size_within_congr`: the two absolute statements are
  invariant under equality of rational values (`RationalArgmin.rationalEq`);
  `gap_abs_of_scale`, `size_within_of_scale` are the same from the cleared equation
  `den v·|num u| = den u·|num v|` (equal values up to sign).
* `gap_abs_of_not_within`: `¬ |c| ≤ H/S` and `e/F ≤ H/S` give `|c| ≥ e/F`.

Results on Gaussian rationals (`lower q e F` is `|q| ≥ e/F`,
`GaussianRationalLowerBounds.lower`):

* `lower_of_real_gap`, `lower_of_imaginary_gap`: `|re q| ≥ e/F`, respectively `|im q| ≥ e/F`,
  gives `|q| ≥ e/F`.
* `apart_of_real_gap`: `re (c − r) ≥ e/F` gives `|c − r| ≥ e/F`;
  `apart_of_imaginary_gap`: `|im (c − r)| ≥ e/F` gives `|c − r| ≥ e/F`.
* `real_difference_order`, `real_gap_mono`: if `re c' ≤ re c` and `re r ≤ re r'`, then
  `re (c' − r') ≤ re (c − r)`, and `re (c' − r') ≥ e/F` gives `re (c − r) ≥ e/F`.
* `imaginary_difference_eq`: `im c = im y` gives `im (c − r) = im (y − r)`;
  `eq_of_representations`: two codes with representations of the same value are equal as
  rationals; `rational_eq_symm`, `rational_eq_trans`, `rational_eq_of_eq`.
* `apart_of_outside`: if `im c = im y`, `¬ |im (y − r)| ≤ H/S` and `e/F ≤ H/S`, then
  `|c − r| ≥ e/F`.

Hypotheses: exactly those in the signatures (`1 ≤ F`, `1 ≤ S` where a denominator is cancelled).
Nothing about lists is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostGap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_sq)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE rationalEq rationalLE_congr rationalEq_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalSyntheticBounds (add_monotone)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## Rational codes -/

/-- `c ≥ e/F` for a rational code `c`. -/
def gapAbove (c e F : PTm n) : Fm PTm n :=
  le (e * denominatorOf c + F * (numeratorOf c).neg) (F * (numeratorOf c).pos)

/-- `|c| ≥ e/F` for a rational code `c`. -/
def gapAbs (c e F : PTm n) : Fm PTm n := le (e * denominatorOf c) (F * zabs (numeratorOf c))

/-- `|c| ≤ H/S` for a rational code `c`. -/
def sizeWithin (c H S : PTm n) : Fm PTm n := le (S * zabs (numeratorOf c)) (H * denominatorOf c)

ipra_subst gapAbove [numeratorOf, ZT.subst]
ipra_subst gapAbs [zabs, Probability.Variance.ad, ZT.subst, numeratorOf]
ipra_subst sizeWithin [zabs, Probability.Variance.ad, ZT.subst, numeratorOf]

/-- `c ≥ e/F` gives `|c| ≥ e/F`. -/
theorem gap_abs_of_above (c e F : PTm n) (h : Γ ⊢[PRAAx] gapAbove c e F) :
    Γ ⊢[PRAAx] gapAbs c e F := by
  have m := Common.le_add_monus (Γ := Γ) (numeratorOf c).pos (numeratorOf c).neg
  have h' : Γ ⊢[PRAAx] le (e * denominatorOf c + F * (numeratorOf c).neg)
    (F * (numeratorOf c).pos) := h
  show Γ ⊢[PRAAx] le (e * denominatorOf c)
    (F * (monus (numeratorOf c).pos (numeratorOf c).neg +
      monus (numeratorOf c).neg (numeratorOf c).pos))
  ipra_le sl h' + 𝔞 F * sl m + 𝔞 F * 𝔞 (monus (numeratorOf c).neg (numeratorOf c).pos)

/-- `u ≤ v` and `u ≥ e/F` give `v ≥ e/F`. -/
theorem gap_above_mono (u v e F : PTm n) (hle : Γ ⊢[PRAAx] rationalLE u v)
    (hg : Γ ⊢[PRAAx] gapAbove u e F) : Γ ⊢[PRAAx] gapAbove v e F := by
  have h1 : Γ ⊢[PRAAx] le
      ((numeratorOf u).pos * denominatorOf v + (numeratorOf v).neg * denominatorOf u)
      ((numeratorOf v).pos * denominatorOf u + (numeratorOf u).neg * denominatorOf v) := hle
  have h2 : Γ ⊢[PRAAx] le (e * denominatorOf u + F * (numeratorOf u).neg)
    (F * (numeratorOf u).pos) := hg
  refine Common.mul_cancel_le (RationalArgmin.denominator_positive u) ?_
  show Γ ⊢[PRAAx] le (denominatorOf u * (e * denominatorOf v + F * (numeratorOf v).neg))
    (denominatorOf u * (F * (numeratorOf v).pos))
  ipra_le 𝔞 F * sl h1 + 𝔞 (denominatorOf v) * sl h2

/-- Equal rational values have proportional absolute numerators. -/
theorem abs_scale_of_eq (u v : PTm n) (h : Γ ⊢[PRAAx] rationalEq u v) :
    Γ ⊢[PRAAx] denominatorOf v * zabs (numeratorOf u) ≐ denominatorOf u * zabs (numeratorOf v) := by
  have h' : Γ ⊢[PRAAx]
    (numeratorOf u).pos * denominatorOf v + (numeratorOf v).neg * denominatorOf u ≐
      (numeratorOf v).pos * denominatorOf u + (numeratorOf u).neg * denominatorOf v := h
  have e := natEq h'
  have value : ZT.toZ Γ (ZT.ofNat (denominatorOf v) * numeratorOf u) =
      ZT.toZ Γ (ZT.ofNat (denominatorOf u) * numeratorOf v) := by
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    rw [toZ_def, toZ_def]
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e
    linear_combination e
  exact (zabs_scale _ _).eqSymm.eqTrans ((zabs_congr value).eqTrans (zabs_scale _ _))

/-- `|u| ≥ e/F` passes to a code with the same absolute value. -/
theorem gap_abs_of_scale (u v e F : PTm n)
    (scale : Γ ⊢[PRAAx] denominatorOf v * zabs (numeratorOf u) ≐
      denominatorOf u * zabs (numeratorOf v))
    (hg : Γ ⊢[PRAAx] gapAbs u e F) : Γ ⊢[PRAAx] gapAbs v e F := by
  have K := natEq scale
  have hg' : Γ ⊢[PRAAx] le (e * denominatorOf u) (F * zabs (numeratorOf u)) := hg
  refine Common.mul_cancel_le (RationalArgmin.denominator_positive u) ?_
  show Γ ⊢[PRAAx] le (denominatorOf u * (e * denominatorOf v))
    (denominatorOf u * (F * zabs (numeratorOf v)))
  ipra_le 𝔞 (denominatorOf v) * sl hg' with -(𝔞 F) * K

/-- `|u| ≤ H/S` passes to a code with the same absolute value. -/
theorem size_within_of_scale (u v H S : PTm n)
    (scale : Γ ⊢[PRAAx] denominatorOf v * zabs (numeratorOf u) ≐
      denominatorOf u * zabs (numeratorOf v))
    (hw : Γ ⊢[PRAAx] sizeWithin u H S) : Γ ⊢[PRAAx] sizeWithin v H S := by
  have K := natEq scale
  have hw' : Γ ⊢[PRAAx] le (S * zabs (numeratorOf u)) (H * denominatorOf u) := hw
  refine Common.mul_cancel_le (RationalArgmin.denominator_positive u) ?_
  show Γ ⊢[PRAAx] le (denominatorOf u * (S * zabs (numeratorOf v)))
    (denominatorOf u * (H * denominatorOf v))
  ipra_le 𝔞 (denominatorOf v) * sl hw' with 𝔞 S * K

/-- `|u| ≥ e/F` is invariant under equality of values. -/
theorem gap_abs_congr (u v e F : PTm n) (h : Γ ⊢[PRAAx] rationalEq u v)
    (hg : Γ ⊢[PRAAx] gapAbs u e F) : Γ ⊢[PRAAx] gapAbs v e F :=
  gap_abs_of_scale u v e F (abs_scale_of_eq u v h) hg

/-- `|u| ≤ H/S` is invariant under equality of values. -/
theorem size_within_congr (u v H S : PTm n) (h : Γ ⊢[PRAAx] rationalEq u v)
    (hw : Γ ⊢[PRAAx] sizeWithin u H S) : Γ ⊢[PRAAx] sizeWithin v H S :=
  size_within_of_scale u v H S (abs_scale_of_eq u v h) hw

/-- `|c| ≤ H/S` is decidable. -/
theorem within_or_not (c H S : PTm n) :
    Γ ⊢[PRAAx] sizeWithin c H S ⋎ neg (sizeWithin c H S) :=
  eq_or_ne _ zero

/-- `¬ |c| ≤ H/S` and `e/F ≤ H/S` give `|c| ≥ e/F`. -/
theorem gap_abs_of_not_within (c e F H S : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (heH : Γ ⊢[PRAAx] le (e * S) (F * H)) (out : Γ ⊢[PRAAx] neg (sizeWithin c H S)) :
    Γ ⊢[PRAAx] gapAbs c e F := by
  refine .orE (lt_or_le (H * denominatorOf c) (S * zabs (numeratorOf c))) ?_
    (.botE _ (.impE out.wk Prf.hyp0))
  have far : (lt (H * denominatorOf c) (S * zabs (numeratorOf c)) :: Γ) ⊢[PRAAx]
      le (H * denominatorOf c) (S * zabs (numeratorOf c)) := le_of_lt Prf.hyp0
  have heH' := heH.wk (ψ := lt (H * denominatorOf c) (S * zabs (numeratorOf c)))
  refine Common.mul_cancel_le hS.wk ?_
  show _ ⊢[PRAAx] le (S * (e * denominatorOf c)) (S * (F * zabs (numeratorOf c)))
  exact le_trans (b := F * (H * denominatorOf c))
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (denominatorOf c) heH'))
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left F far))

/-! ## Gaussian rationals -/

/-- The numerator of `|q|²` at the raw denominator. -/
theorem norm_raw_value (q : PTm n) :
    𝔞 (ComplexLogarithmRemainder.normSq (rawGaussian q)) =
      (𝔞 (zabs (numeratorOf (fstT q))) * 𝔞 (denominatorOf (sndT q))) ^ 2 +
        (𝔞 (zabs (numeratorOf (sndT q))) * 𝔞 (denominatorOf (fstT q))) ^ 2 := by
  have r := zabs_sq (Γ := Γ) (numeratorOf (fstT q))
  have i := zabs_sq (Γ := Γ) (numeratorOf (sndT q))
  simp only [Q.mk_mul, map_mul] at r i
  simp only [rawGaussian, ComplexLogarithmRemainder.normSq_code, ZT.toZ_mul, ZT.toZ_ofNat]
  linear_combination -(𝔞 (denominatorOf (sndT q))) ^ 2 * r -
    (𝔞 (denominatorOf (fstT q))) ^ 2 * i

/-- `|re q| ≥ e/F` gives `|q| ≥ e/F`. -/
theorem lower_of_real_gap (q e F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] gapAbs (fstT q) e F) : Γ ⊢[PRAAx] lower q e F := by
  have nv := norm_raw_value (Γ := Γ) q
  have h' : Γ ⊢[PRAAx] le (e * denominatorOf (fstT q)) (F * zabs (numeratorOf (fstT q))) := h
  refine lower_from_representation q (rawGaussian q) (rawDen q) e F (raw_den_positive q) hF
    (raw_represents q) ?_
  show Γ ⊢[PRAAx] le (e * e * ((denominatorOf (fstT q) * denominatorOf (sndT q)) *
      (denominatorOf (fstT q) * denominatorOf (sndT q))))
    (F * F * ComplexLogarithmRemainder.normSq (rawGaussian q))
  ipra_le (𝔞 (denominatorOf (sndT q))) ^ 2 * sl h' *
      (𝔞 F * 𝔞 (zabs (numeratorOf (fstT q))) + 𝔞 e * 𝔞 (denominatorOf (fstT q))) +
    (𝔞 F) ^ 2 * (𝔞 (zabs (numeratorOf (sndT q))) * 𝔞 (denominatorOf (fstT q))) ^ 2
    with 𝔞 F * 𝔞 F * nv

/-- `|im q| ≥ e/F` gives `|q| ≥ e/F`. -/
theorem lower_of_imaginary_gap (q e F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] gapAbs (sndT q) e F) : Γ ⊢[PRAAx] lower q e F := by
  have nv := norm_raw_value (Γ := Γ) q
  have h' : Γ ⊢[PRAAx] le (e * denominatorOf (sndT q)) (F * zabs (numeratorOf (sndT q))) := h
  refine lower_from_representation q (rawGaussian q) (rawDen q) e F (raw_den_positive q) hF
    (raw_represents q) ?_
  show Γ ⊢[PRAAx] le (e * e * ((denominatorOf (fstT q) * denominatorOf (sndT q)) *
      (denominatorOf (fstT q) * denominatorOf (sndT q))))
    (F * F * ComplexLogarithmRemainder.normSq (rawGaussian q))
  ipra_le (𝔞 (denominatorOf (fstT q))) ^ 2 * sl h' *
      (𝔞 F * 𝔞 (zabs (numeratorOf (sndT q))) + 𝔞 e * 𝔞 (denominatorOf (sndT q))) +
    (𝔞 F) ^ 2 * (𝔞 (zabs (numeratorOf (fstT q))) * 𝔞 (denominatorOf (sndT q))) ^ 2
    with 𝔞 F * 𝔞 F * nv

/-- The real part of a difference. -/
theorem real_difference (x r : PTm n) :
    Γ ⊢[PRAAx] fstT (qsub x r) ≐
      RationalArithmetic.add (fstT x) (RationalArithmetic.negative (fstT r)) :=
  (fst_pair _ _).eqTrans (RationalAlgebra.add_congr (.eqRefl (fstT x))
    (fst_pair _ _ : Γ ⊢[PRAAx] fstT (qnegative r) ≐ RationalArithmetic.negative (fstT r)))

/-- The imaginary part of a difference. -/
theorem imaginary_difference (x r : PTm n) :
    Γ ⊢[PRAAx] sndT (qsub x r) ≐
      RationalArithmetic.add (sndT x) (RationalArithmetic.negative (sndT r)) :=
  (snd_pair _ _).eqTrans (RationalAlgebra.add_congr (.eqRefl (sndT x))
    (snd_pair _ _ : Γ ⊢[PRAAx] sndT (qnegative r) ≐ RationalArithmetic.negative (sndT r)))

/-- **A real gap is a distance**: `re (c − r) ≥ e/F` gives `|c − r| ≥ e/F`. -/
theorem apart_of_real_gap (c r e F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] gapAbove (fstT (qsub c r)) e F) : Γ ⊢[PRAAx] lower (qsub c r) e F :=
  lower_of_real_gap (qsub c r) e F hF (gap_abs_of_above _ e F h)

/-- **An imaginary gap is a distance**: `|im (c − r)| ≥ e/F` gives `|c − r| ≥ e/F`. -/
theorem apart_of_imaginary_gap (c r e F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] gapAbs (sndT (qsub c r)) e F) : Γ ⊢[PRAAx] lower (qsub c r) e F :=
  lower_of_imaginary_gap (qsub c r) e F hF h

/-- `re c' ≤ re c` and `re r ≤ re r'` give `re (c' − r') ≤ re (c − r)`. -/
theorem real_difference_order (c c' r r' : PTm n)
    (hc : Γ ⊢[PRAAx] rationalLE (fstT c') (fstT c))
    (hr : Γ ⊢[PRAAx] rationalLE (fstT r) (fstT r')) :
    Γ ⊢[PRAAx] rationalLE (fstT (qsub c' r')) (fstT (qsub c r)) :=
  rationalLE_congr (real_difference c' r').eqSymm (real_difference c r).eqSymm
    (add_monotone _ _ _ _ hc (RationalAlgebra.negative_antitone _ _ hr))

/-- **The real gap is monotone**: if `re c' ≤ re c`, `re r ≤ re r'` and `re (c' − r') ≥ e/F`,
then `re (c − r) ≥ e/F`. -/
theorem real_gap_mono (c c' r r' e F : PTm n)
    (hc : Γ ⊢[PRAAx] rationalLE (fstT c') (fstT c))
    (hr : Γ ⊢[PRAAx] rationalLE (fstT r) (fstT r'))
    (h : Γ ⊢[PRAAx] gapAbove (fstT (qsub c' r')) e F) :
    Γ ⊢[PRAAx] gapAbove (fstT (qsub c r)) e F :=
  gap_above_mono _ _ e F (real_difference_order c c' r r' hc hr) h

/-- Equality of rational values is symmetric. -/
theorem rational_eq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] rationalEq b a := h.eqSymm

/-- Equality of rational values is transitive. -/
theorem rational_eq_trans {a b c : PTm n} (hab : Γ ⊢[PRAAx] rationalEq a b)
    (hbc : Γ ⊢[PRAAx] rationalEq b c) : Γ ⊢[PRAAx] rationalEq a c :=
  RationalArgmin.antisymm
    (RationalArgmin.transitive (RationalArgmin.eq_le hab) (RationalArgmin.eq_le hbc))
    (RationalArgmin.transitive (RationalArgmin.eq_le (rational_eq_symm hbc))
      (RationalArgmin.eq_le (rational_eq_symm hab)))

/-- A derived equation of codes is an equality of values. -/
theorem rational_eq_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] rationalEq a b :=
  rationalEq_congr (.eqRefl a) h (.eqRefl _ : Γ ⊢[PRAAx] rationalEq a a)

/-- Two rational codes with representations of the same value are equal as rationals. -/
theorem eq_of_representations (c d : PTm n) (a b : ZT n) (A B : PTm n)
    (hc : Γ ⊢[PRAAx] RationalArithmetic.represents c a A)
    (hd : Γ ⊢[PRAAx] RationalArithmetic.represents d b B)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (h : ZT.toZ Γ (a * ZT.ofNat B) = ZT.toZ Γ (b * ZT.ofNat A)) : Γ ⊢[PRAAx] rationalEq c d :=
  RationalArgmin.antisymm
    (RationalArithmetic.order_of_representations c d a b A B hc hd hA hB
      (zle_of_toZ zero (by simp only [Q.mk_zero, map_zero]; linear_combination h)))
    (RationalArithmetic.order_of_representations d c b a B A hd hc hB hA
      (zle_of_toZ zero (by simp only [Q.mk_zero, map_zero]; linear_combination -h)))

/-- `im c = im y` gives `im (c − r) = im (y − r)`. -/
theorem imaginary_difference_eq (c y r : PTm n)
    (h : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y)) :
    Γ ⊢[PRAAx] rationalEq (sndT (qsub c r)) (sndT (qsub y r)) :=
  rationalEq_congr (imaginary_difference c r).eqSymm (imaginary_difference y r).eqSymm
    (RationalArgmin.antisymm
      (add_monotone (sndT c) (sndT y) _ _ (RationalArgmin.eq_le h)
        (RationalArgmin.reflexive (RationalArithmetic.negative (sndT r))))
      (add_monotone (sndT y) (sndT c) _ _ (RationalArgmin.eq_le (rational_eq_symm h))
        (RationalArgmin.reflexive (RationalArithmetic.negative (sndT r)))))

/-- **A point outside the strip of half-height `H/S` about the height of `c` is far from `c`**:
if `im c = im y`, `¬ |im (y − r)| ≤ H/S` and `e/F ≤ H/S`, then `|c − r| ≥ e/F`. -/
theorem apart_of_outside (c y r e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (out : Γ ⊢[PRAAx] neg (sizeWithin (sndT (qsub y r)) H S)) :
    Γ ⊢[PRAAx] lower (qsub c r) e F :=
  apart_of_imaginary_gap c r e F hF
    (gap_abs_congr _ _ e F (rational_eq_symm (imaginary_difference_eq c y r height))
      (gap_abs_of_not_within _ e F H S hS heH out))

#print axioms apart_of_real_gap
#print axioms apart_of_imaginary_gap
#print axioms real_gap_mono
#print axioms apart_of_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostGap
