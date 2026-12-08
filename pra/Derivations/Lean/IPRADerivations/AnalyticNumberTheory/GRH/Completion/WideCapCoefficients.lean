import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTransfer

/-!
# Coefficient caps of the short window from a germ cap on the disk of radius thirty-two

Notation as in `FinitePolePilotDisk`: `z` is the normalized leftward coordinate about the current
centre, `c_j(N)` is the `j`-th Taylor coefficient of the positive quadrature over its first `N`
nodes (`column (matrix weight argument) j N y`), `C` is a germ polynomial of degree `d` with
coefficients `γ_j`.

The pilot caps the germ on `|z| ≤ 4`. Here the germ is capped by `B` on the wider disk
`|z| ≤ 32` (design (b) of the work package; see `WideCapOverlap` for the reason). The Cauchy
estimate on that disk is `|γ_j| ≤ B / 32^j`, and the coefficient table of the long window `N` at
precision `p` (`FinitePolePilotTransfer.coefficientRows`) is `|c_j(N) - γ_j| ≤ 8^j / 2^p`. The
coefficients of a window `M ≤ N` are nonnegative and at most those of `N`. Hence, for `j ≤ d`,

  `0 ≤ c_j(M) ≤ B / 2^(5j) + 2^(3j) / 2^p`                                   (`moment_cap`).

Two consequences are recorded as bounded tables (`columnCaps`):

* `low_caps`:  `c_j(M) ≤ (B+1) / 2^(5j)` for `j ≤ I`, if `I ≤ d` and `8 I ≤ p`;
* `high_caps`: `c_j(M) ≤ (B+1) / 2^j`    for `j ≤ d`, if `4 d ≤ p`.

Also: `disk_circle` (a cap on a disk of integer radius gives the cap on its boundary circle) and
`disk_cap_mono` (a cap on a disk gives the cap on a smaller concentric disk), so that the wide cap
supplies the cap on `|z| ≤ 4` that the pilot consumes.

Not proved here: nothing is assumed beyond the displayed hypotheses of each theorem (positivity of
the weights and arguments of the window `N`, length and canonical coefficients of the germ, the
wide cap, the coefficient table, and the order relations between `I`, `d`, `p`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_radius_scale norm_from_distance_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (column subst_column)
open GaussianRationalHorner (canonical evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at)
open FinitePolePilotTail (positive_terms_mono)
open FinitePolePilotTransfer (coefficientRows subst_coefficientRows rows_at)
open PrimeRemainderCauchyScaledCircle
  (unitCircle evaluatedCircle coefficient_bound subst_unitCircle subst_evaluatedCircle)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open PrimeRemainderPositiveLaplaceDisk (positive_moment)
open PrimeRemainderPositiveLaplaceMoments (matrix moment_cutoff_order)
open RationalArgmin (rationalLE transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Disks and circles -/

/-- A cap on the disk of integer radius `R` gives the cap on its boundary circle. -/
theorem disk_circle (C R B : PTm n) (cap : Γ ⊢[PRAAx] diskCap C R one B one) :
    Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint R one) B one := by
  unfold evaluatedCircle
  ipra_enter [hz] with [cap] using [subst_diskCap,subst_unitCircle,subst_radiusPoint]
  exact disk_cap_at _ _ _ _ _ _ cap
    (bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
      (bounded_product_one_right (le_refl one) (radius_bounded _ one (le_refl one))
        (GaussianRationalPowerAlgebra.unit_bounded (var 0) hz)))

/-- A cap on the disk of radius `R` gives the same cap on the disk of radius `R' ≤ R`. -/
theorem disk_cap_mono (C R R' B : PTm n) (hR : Γ ⊢[PRAAx] le R' R)
    (cap : Γ ⊢[PRAAx] diskCap C R one B one) : Γ ⊢[PRAAx] diskCap C R' one B one := by
  unfold diskCap
  ipra_enter [hw] with [hR,cap] using [subst_diskCap]
  exact disk_cap_at _ _ _ _ _ _ cap
    (bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (mul_le_mul_right one hR) hw)

/-- The wide cap contains the cap of the pilot on the disk of radius four. -/
theorem pilot_cap (C B : PTm n) (wide : Γ ⊢[PRAAx] diskCap C (num 32) one B one) :
    Γ ⊢[PRAAx] diskCap C (num 4) one B one :=
  disk_cap_mono C (num 32) (num 4) B (le_of_eq_add (d := num 28) (by ipra_ring)) wide

theorem canonical_at (C d J j : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients C d J)
    (hj : Γ ⊢[PRAAx] lt j J) : Γ ⊢[PRAAx] canonical (coefficient C d j) := by
  ipra_elim h at j with [hj] using [canonicalCoefficients]

/-! ### One coefficient -/

private theorem two_pow_five : Γ ⊢[PRAAx] pw two (num 5) ≐ (num 32 : PTm n) := by
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  have eight : Γ ⊢[PRAAx] pw two (num 3) ≐ num 8 :=
    (pw_succ two two).eqTrans ((congrMul four (.eqRefl two)).eqTrans (by ipra_ring))
  have sixteen : Γ ⊢[PRAAx] pw two (num 4) ≐ num 16 :=
    (pw_succ two (num 3)).eqTrans ((congrMul eight (.eqRefl two)).eqTrans (by ipra_ring))
  exact (pw_succ two (num 4)).eqTrans ((congrMul sixteen (.eqRefl two)).eqTrans (by ipra_ring))

private theorem wide_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 32) j ≐ unit (num 5*j) :=
  (congrAp2 powF (.eqRefl _) two_pow_five.eqSymm).eqTrans (pw_pow two (num 5) j)

/-- `0 ≤ c_j(M) ≤ B / 2^(5j) + 2^(3j) / 2^p`, written over the common denominator
`2^p · 2^(5j)`. -/
theorem moment_cap (weight argument : PTm 2) (M N d y C B p j : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (hc : Γ ⊢[PRAAx] canonical (coefficient C d j))
    (wide : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 32) one) B one)
    (row : Γ ⊢[PRAAx] distanceBounded (column (matrix weight argument) j N y) (coefficient C d j)
      (unit (num 3*j)) (unit p)) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y)
      (unit (num 3*j)*unit (num 5*j)+B*unit p) (unit p*unit (num 5*j)) := by
  have hs := unit_positive (Γ := Γ) (num 5*j)
  have ht := unit_positive (Γ := Γ) p
  have hd := positive_product _ _ ht hs
  have out := coefficient_bound C d j (num 32) one B one hC hj hc (Common.one_le_succ (num 31))
    (le_refl one) (le_refl one) wide
  have one_power : Γ ⊢[PRAAx] pw (one : PTm n) j ≐ one := Order.pw_one_base j
  have large0 : Γ ⊢[PRAAx] bounded (coefficient C d j) B (unit (num 5*j)) :=
    bound_congr (.eqRefl _) ((congrMul one_power (.eqRefl B)).eqTrans (one_mul B))
      ((Common.mul_one_right _).eqTrans (wide_power j)) out
  have near : Γ ⊢[PRAAx] distanceBounded (column (matrix weight argument) j N y) (coefficient C d j)
      (unit (num 3*j)*unit (num 5*j)) (unit p*unit (num 5*j)) := distance_radius_scale ht hs row
  have large : Γ ⊢[PRAAx] bounded (coefficient C d j) (B*unit p) (unit p*unit (num 5*j)) :=
    bounded_radius_mono _ B (unit (num 5*j)) (B*unit p) (unit p*unit (num 5*j)) hs hd
      (le_of_eq_add (d := zero) (by ipra_ring)) large0
  have full := norm_from_distance_same hd near large
  have hwM := positive_terms_mono weight M N y hMN hw
  have haM := positive_terms_mono argument M N y hMN ha
  have realN := (GaussianPositiveAxisBound.bounded_iff_scalar_le _ _ _ (sum_canonical _ _ _)
    (positive_moment weight argument j N y hw ha) hd).iffMp full
  have order := moment_cutoff_order weight argument j M N y hMN hw ha
  exact (GaussianPositiveAxisBound.bounded_iff_scalar_le _ _ _ (sum_canonical _ _ _)
    (positive_moment weight argument j M y hwM haM) hd).iffMpr (transitive order realN)

/-! ### Payments -/

private theorem pay_low (E S B T : PTm n) (h : Γ ⊢[PRAAx] le (E*S) T) :
    Γ ⊢[PRAAx] le ((E*S+B*T)*S) ((B+one)*(T*S)) :=
  le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right S (add_le_add₂ h (le_refl (B*T))))

private theorem pay_high (E S B T U : PTm n) (h₁ : Γ ⊢[PRAAx] le (E*U) T) (h₂ : Γ ⊢[PRAAx] le U S) :
    Γ ⊢[PRAAx] le ((E*S+B*T)*U) ((B+one)*(T*S)) :=
  le_congr (by ipra_ring) (by ipra_ring)
    (add_le_add₂ (mul_le_mul_right S h₁) (mul_le_mul_left (B*T) h₂))

/-! ### The tables -/

/-- `|c_j(M)| ≤ A / 2^(s j)` for every `j < J`. -/
def columnCaps (weight argument : PTm 2) (M J y A s : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    bounded (column (matrix weight argument) (var 0) (Syn.shift M) (Syn.shift y)) (Syn.shift A)
      (unit (Syn.shift s*var 0)))
ipra_subst columnCaps [Syn.shift_subst,Syn.subst_shift]

theorem caps_at (weight argument : PTm 2) (M J y A s j : PTm n)
    (h : Γ ⊢[PRAAx] columnCaps weight argument M J y A s) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) A (unit (s*j)) := by
  ipra_elim h at j with [hj] using [columnCaps]

private theorem cap_row (weight argument : PTm 2) (M N d y C B p j : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 32) one) B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y)
      (unit (num 3*j)*unit (num 5*j)+B*unit p) (unit p*unit (num 5*j)) :=
  moment_cap weight argument M N d y C B p j hMN hw ha hC hj (canonical_at C d (succ d) j hcan hj) wide
    (rows_at weight argument N d y C p j obs hj)

private theorem low_row (weight argument : PTm 2) (M N d I y C B p j : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 32) one) B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (hI : Γ ⊢[PRAAx] le I d) (h8 : Γ ⊢[PRAAx] le (num 8*I) p) (hj : Γ ⊢[PRAAx] lt j (succ I)) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) (B+one) (unit (num 5*j)) := by
  have hjd : Γ ⊢[PRAAx] lt j (succ d) := lt_of_lt_of_le hj (Common.lt_succ_of_le hI)
  have h8j : Γ ⊢[PRAAx] le (num 8*j) p := le_trans (mul_le_mul_left (num 8) (Common.le_of_lt_succ hj)) h8
  have raw := cap_row weight argument M N d y C B p j hMN hw ha hC hcan wide obs hjd
  have e8 : Γ ⊢[PRAAx] unit (num 3*j)*unit (num 5*j) ≐ unit (num 8*j) :=
    (pw_add two (num 3*j) (num 5*j)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  have small : Γ ⊢[PRAAx] le (unit (num 3*j)*unit (num 5*j)) (unit p) :=
    le_congr e8.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two h8j)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (unit_positive p) (unit_positive (num 5*j)))
    (unit_positive (num 5*j)) (pay_low _ _ _ _ small) raw

private theorem high_row (weight argument : PTm 2) (M N d y C B p j : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 32) one) B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (h4 : Γ ⊢[PRAAx] le (num 4*d) p) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) (B+one) (unit (one*j)) := by
  have h4j : Γ ⊢[PRAAx] le (num 4*j) p := le_trans (mul_le_mul_left (num 4) (Common.le_of_lt_succ hj)) h4
  have raw := cap_row weight argument M N d y C B p j hMN hw ha hC hcan wide obs hj
  have e4 : Γ ⊢[PRAAx] unit (num 3*j)*unit j ≐ unit (num 4*j) :=
    (pw_add two (num 3*j) j).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  have small₁ : Γ ⊢[PRAAx] le (unit (num 3*j)*unit j) (unit p) :=
    le_congr e4.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two h4j)
  have small₂ : Γ ⊢[PRAAx] le (unit j) (unit (num 5*j)) :=
    pw_le_pw_exp Common.one_le_two
      (le_congr (one_mul j) (.eqRefl _) (mul_le_mul_right j (Common.one_le_succ (num 4))))
  have main : Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) (B+one) (unit j) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ (unit_positive p) (unit_positive (num 5*j)))
      (unit_positive j) (pay_high _ _ _ _ _ small₁ small₂) raw
  exact bound_congr (.eqRefl _) (.eqRefl _) (congrAp2 powF (one_mul j).eqSymm (.eqRefl two)) main

/-- `c_j(M) ≤ (B+1) / 2^(5j)` for `j ≤ I`, if `I ≤ d` and `8 I ≤ p`. -/
theorem low_caps (weight argument : PTm 2) (M N d I y C B p : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 32) one) B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (hI : Γ ⊢[PRAAx] le I d) (h8 : Γ ⊢[PRAAx] le (num 8*I) p) :
    Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5) := by
  unfold columnCaps
  ipra_enter [hj] with [hMN,hw,ha,hC,hcan,wide,obs,hI,h8] using [subst_positiveTerms,subst_length,
    subst_canonicalCoefficients,subst_evaluatedCircle,subst_coefficientRows,subst_radiusPoint,PTm.subst_num]
  exact low_row weight argument _ _ _ _ _ _ _ _ (var 0) hMN hw ha hC hcan wide obs hI h8 hj

/-- `c_j(M) ≤ (B+1) / 2^j` for `j ≤ d`, if `4 d ≤ p`. -/
theorem high_caps (weight argument : PTm 2) (M N d y C B p : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 32) one) B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (h4 : Γ ⊢[PRAAx] le (num 4*d) p) :
    Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one := by
  unfold columnCaps
  ipra_enter [hj] with [hMN,hw,ha,hC,hcan,wide,obs,h4] using [subst_positiveTerms,subst_length,
    subst_canonicalCoefficients,subst_evaluatedCircle,subst_coefficientRows,subst_radiusPoint,PTm.subst_num]
  exact high_row weight argument _ _ _ _ _ _ _ (var 0) hMN hw ha hC hcan wide obs h4 hj

#print axioms moment_cap
#print axioms low_caps
#print axioms high_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapCoefficients
