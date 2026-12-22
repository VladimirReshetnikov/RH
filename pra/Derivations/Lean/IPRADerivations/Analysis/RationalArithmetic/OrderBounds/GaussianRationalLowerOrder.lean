import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-!
# Order of lower bounds of Gaussian rational values, their powers and multiples

`lower q A B` (`GaussianRationalLowerBounds.lower`) says `|q| ≥ A/B`; `bounded q C D` says
`|q| ≤ C/D`; `positive q` (`GaussianPositiveRealArithmetic.positive`) says that `q` is a
nonnegative real. All values are arbitrary Gaussian rationals.

## Results

* `lower_mono`: `|q| ≥ A/B` and `C·B ≤ A·D` give `|q| ≥ C/D`;
* `apart_of_eventual_lower` converts an eventual positive bound into a reciprocal-name clock.
* `lower_upper_order`: `|q| ≥ A/B` and `|q| ≤ C/D` give `A·D ≤ C·B`;
* `power_lower`: `|q| ≥ A/B`, `1 ≤ B` give `|q^k| ≥ A^k/B^k` (the numerator is kept;
  `GaussianBarnesCanonicalFactorApartness.power_lower` is the case `A = 1`);
* `scaled_power_positive`: `a·q^t` is a nonnegative real if `a` and `q` are;
* `scaled_power_lower`: `|a| ≥ an/ad`, `|q| ≥ qn/qd`, `1 ≤ ad`, `1 ≤ qd` give
  `|a·q^t| ≥ (an·qn^t)/(ad·qd^t)`;
* `scaled_power_numerator`, `scaled_power_denominator`: `1 ≤ an·qn^t` and `1 ≤ ad·qd^t` from
  `1 ≤ an, qn` and `1 ≤ ad, qd`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.GaussianRationalLowerOrder

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalHorner (qmul ofGaussian_represents positive_product)
open GaussianRationalMetric (bounded squared_tolerance_represents comparison_to_cleared
  comparison_of_cleared)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianPositiveRealArithmetic (positive positive_multiply positive_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Order of lower bounds -/

/-- `|q| ≥ A/B` and `C·B ≤ A·D` give `|q| ≥ C/D`. -/
theorem lower_mono (q A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hCD : Γ ⊢[PRAAx] le (C*B) (A*D)) (h : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx] lower q C D :=
  RationalArgmin.transitive (comparison_of_cleared _ _ (C*C) (A*A) (D*D) (B*B)
    (positive_product _ _ hD hD) (positive_product _ _ hB hB) (squared_tolerance_represents C D hD)
    (squared_tolerance_represents A B hB) (le_congr (by ipra_ring) (by ipra_ring) (sq_le_sq hCD))) h

/-- If every observation from stage `k` has norm at least `A/B > 0`, the clock
`k + binaryLength B` witnesses apartness from zero. -/
theorem apart_of_eventual_lower (f : PR 2) (x k A B : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (h : ∀ s : PTm n, (Γ ⊢[PRAAx] le k s) → (Γ ⊢[PRAAx] lower (ap2 f s x) A B)) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart f (k + binaryLength B) x := by
  let c := k + binaryLength B
  let t := GaussianNameReciprocal.anchor c
  have ht : Γ ⊢[PRAAx] le k t := le_trans (le_add_right _ _) (le_add_right _ _)
  have den : Γ ⊢[PRAAx] le B (unit c) := le_trans (binary_length_correct B).andE₁
    (GaussianFactorBudget.power_monotone_length two _ _ Common.one_le_two (le_add_left _ _))
  exact lower_mono _ A B one (unit c) hB (unit_positive _)
    (le_trans (mul_le_mul_left one den) (mul_le_mul_right _ hA)) (h t ht)

/-- `|q| ≥ A/B` and `|q| ≤ C/D` give `A·D ≤ C·B`. -/
theorem lower_upper_order (q A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (low : Γ ⊢[PRAAx] lower q A B) (up : Γ ⊢[PRAAx] bounded q C D) :
    Γ ⊢[PRAAx] le (A*D) (C*B) :=
  Common.le_of_sq_le (le_congr (by ipra_ring) (by ipra_ring)
    (comparison_to_cleared _ _ (A*A) (C*C) (B*B) (D*D) (squared_tolerance_represents A B hB)
      (squared_tolerance_represents C D hD) (RationalArgmin.transitive low up)))

/-! ### Powers and multiples -/

/-- `|q| ≥ A/B` and `1 ≤ B` give `|q^k| ≥ A^k/B^k`. -/
theorem power_lower (q A B k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx] lower (power q k) (pw A k) (pw B k) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] lower (Syn.shift q) (Syn.shift A) (Syn.shift B) := by
    simpa [Fm.shift, Syn.shift] using hq.shift
  have ds : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift B) := by
    simpa [Fm.shift, Syn.shift, one] using hB.shift
  have all : Γ ⊢[PRAAx] .all (lower (power (Syn.shift q) (var 0)) (pw (Syn.shift A) (var 0))
      (pw (Syn.shift B) (var 0))) := by
    ipra_qfind (le_QF _ _) [GaussianRationalLowerBounds.subst_lower,
      GaussianRationalReciprocal.subst_power, subst_ap2, one]
    · exact lower_congr (power_zero q).eqSymm (pw_zero A).eqSymm (pw_zero B).eqSymm
        (lower_from_representation _ oneCode one one one (le_refl _) (le_refl _)
          (ofGaussian_represents _ _ (le_refl _)) (le_congr (by ipra_ring)
            (congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqSymm (le_refl _)))
    · exact lower_congr (power_succ _ _).eqSymm (pw_succ _ _).eqSymm (pw_succ _ _).eqSymm
        (product_lower _ _ _ _ _ _ (pw_one_le ds.wk _) ds.wk Prf.hyp0 hs.wk)
  ipra_simpa_inst [GaussianRationalLowerBounds.subst_lower, GaussianRationalReciprocal.subst_power,
    subst_ap2, one] using all.allE k

/-- `lam0·st^t` is a nonnegative real if `lam0` and `st` are. -/
theorem scaled_power_positive (lam0 st t : PTm n) (h0 : Γ ⊢[PRAAx] positive lam0)
    (hst : Γ ⊢[PRAAx] positive st) : Γ ⊢[PRAAx] positive (qmul lam0 (power st t)) :=
  positive_multiply _ _ h0 (positive_power st t hst)

/-- `|lam0| ≥ l0n/l0d` and `|st| ≥ sn/sd` give `|lam0·st^t| ≥ (l0n·sn^t)/(l0d·sd^t)`. -/
theorem scaled_power_lower (lam0 st l0n l0d sn sd t : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d)
    (hsd : Γ ⊢[PRAAx] le one sd) (h0 : Γ ⊢[PRAAx] lower lam0 l0n l0d)
    (hst : Γ ⊢[PRAAx] lower st sn sd) :
    Γ ⊢[PRAAx] lower (qmul lam0 (power st t)) (l0n*pw sn t) (l0d*pw sd t) :=
  product_lower lam0 (power st t) l0n l0d (pw sn t) (pw sd t) hl0d (pw_one_le hsd t) h0
    (power_lower st sn sd t hsd hst)

/-- `1 ≤ l0n·sn^t`. -/
theorem scaled_power_numerator (l0n sn t : PTm n) (hl0n : Γ ⊢[PRAAx] le one l0n)
    (hsn : Γ ⊢[PRAAx] le one sn) : Γ ⊢[PRAAx] le one (l0n*pw sn t) :=
  positive_product _ _ hl0n (pw_one_le hsn t)

/-- `1 ≤ l0d·sd^t`. -/
theorem scaled_power_denominator (l0d sd t : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d)
    (hsd : Γ ⊢[PRAAx] le one sd) : Γ ⊢[PRAAx] le one (l0d*pw sd t) :=
  positive_product _ _ hl0d (pw_one_le hsd t)

#print axioms lower_mono
#print axioms apart_of_eventual_lower
#print axioms lower_upper_order
#print axioms power_lower
#print axioms scaled_power_positive
#print axioms scaled_power_lower
#print axioms scaled_power_numerator
#print axioms scaled_power_denominator

end LeanProofs.IPRA.Analysis.GaussianRationalLowerOrder
