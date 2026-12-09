import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryGerms
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCauchyScaledCircle
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialLowPrefix
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-!
# Truncating a germ table, with the tail paid from a cap on a wider disk

A table `P` of degree `D` (`length P = D+1`, stored highest degree first) is truncated to degree
`d ≤ D` by keeping its coefficients of degrees `0, …, d`
(`truncatedTable P D d = GaussianPolynomialLowPrefix.polynomial P D d`). Proved here, as object
derivations for free terms:

* `truncated_length`, `truncated_canonical`: length `d+1`, canonical coefficients in the format of
  the continuation when the entries of `P` are canonical;
* `truncation_split`: `P(w) = T_d(w) + ∑_{i < D-d} p_{d+1+i} w^{d+1+i}` (`discarded`), exactly;
* `truncation_tail`: a cap `|P| ≤ A/B` on the disk `|w| ≤ R` with `2r ≤ R` gives, on `|w| ≤ r`,
  `|P(w) - T_d(w)| ≤ (D-d)·A/(B·2^{d+1})`. Each discarded coefficient is at most `A/(B R^k)` by the
  Cauchy estimate on the circle `|w| = R` (`PrimeRemainderCauchyScaledCircle.coefficient_bound`),
  so the `k`-th discarded term is at most `A/(B 2^k) ≤ A/(B 2^{d+1})`;
* `truncated_disk_cap`: the truncated table is at most `(A + (D-d)·A)/B` on `|w| ≤ r`;
* `truncation_close`: with the guard `(D-d)·A·2^e ≤ B·2^{d+1}` the truncation error is at most
  `2^-e` on `|w| ≤ r`;
* `truncated_overlap`: tables `P'`, `P` whose change of centre (`chartOverlap`) holds with error
  `2^-(e+1)`, and whose truncations are within `2^-(e+2)` on the unit disk, give the change of
  centre of the truncated tables with error `2^-e`.

Not proved here: no mathematical input is assumed. The wide caps, the canonicity of the entries,
`d ≤ D`, the positivity hypotheses and the guards are hypotheses (named arguments).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical evaluate qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalPowerExpansion (terms terms_lookup subst_terms)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right power)
open GaussianRationalSumSegments (segmentBody segment_body_at prefix_congr prefix_split)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianScalarExponentialProductTail (termsBounded subst_termsBounded sum_bound)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap overlap_at subst_chartOverlap)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle subst_evaluatedCircle subst_unitCircle coefficient_bound)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open LogDerivGermOverlap (new_point_bound old_point_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The truncated table -/

/-- The table `P` of degree `D` truncated to degree `d`. -/
def truncatedTable (P D d : PTm n) : PTm n := GaussianPolynomialLowPrefix.polynomial P D d
ipra_subst truncatedTable [GaussianPolynomialLowPrefix.subst_polynomial]

theorem truncated_length (P D d : PTm n) : Γ ⊢[PRAAx] length (truncatedTable P D d) ≐ succ d :=
  GaussianPolynomialLowPrefix.polynomial_length _ _ _

private theorem entry_canonical (P D i : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hi : Γ ⊢[PRAAx] le i D) :
    Γ ⊢[PRAAx] canonical (entry P i) := by
  have hl : Γ ⊢[PRAAx] lt i (length P) := lt_congr (.eqRefl _) hP.eqSymm (Common.lt_succ_of_le hi)
  ipra_elim hcan at i with [hl] using [GaussianRationalSyntheticDivision.canonicalCoefficients]

private theorem truncated_entry (P D d j : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) :
    Γ ⊢[PRAAx] canonical (coefficient (truncatedTable P D d) d j) :=
  GaussianRationalHorner.canonical_congr
    (GaussianPolynomialLowPrefix.polynomial_lookup P D d (monus d j) (Common.monus_le_self d j))
    (entry_canonical P D _ hP hcan (Common.monus_le_self _ _))

/-- Canonical entries give canonical coefficients of the truncation, in the format of the
continuation. -/
theorem truncated_canonical (P D d J : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) :
    Γ ⊢[PRAAx] canonicalCoefficients (truncatedTable P D d) d J := by
  unfold canonicalCoefficients
  ipra_enter [_hj] with [hP,hcan] using [subst_length,subst_truncatedTable,
    GaussianRationalSyntheticDivision.subst_canonicalCoefficients]
  exact truncated_entry _ _ _ (var 0) hP hcan

/-! ### The exact split -/

/-- The discarded part `∑_{i < D-d} p_{d+1+i} w^{d+1+i}`. -/
def discarded (P D d w : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum segmentBody (monus D d) (GaussianRationalSumSegments.data (terms P D w) (succ d))
ipra_subst discarded [GaussianRationalFiniteSum.subst_sum,GaussianRationalSumSegments.subst_data,subst_terms]

/-- `P(w) = T_d(w) + discarded`. -/
theorem truncation_split (P D d w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] evaluate P w ≐ qadd (evaluate (truncatedTable P D d) w) (discarded P D d w) := by
  have full : Γ ⊢[PRAAx] evaluate P w ≐ GaussianRationalSumSegments.partialSum (terms P D w) (succ D) :=
    evaluate_power_sum P D w hP
  have idx : Γ ⊢[PRAAx] succ D ≐ succ d+monus D d := (congrSucc (eq_add_of_le hd)).eqTrans (by ipra_ring)
  have split := prefix_split (Γ := Γ) (terms P D w) (succ d) (monus D d) (monus D d) (le_refl _)
  have low : Γ ⊢[PRAAx] GaussianRationalSumSegments.partialSum (terms P D w) (succ d) ≐
      evaluate (truncatedTable P D d) w :=
    (GaussianPolynomialLowPrefix.original_evaluation P D d w hd).eqSymm
  exact full.eqTrans ((prefix_congr (.eqRefl _) idx).eqTrans (split.eqTrans (qadd_congr low (.eqRefl _))))

theorem discarded_canonical (P D d w : PTm n) : Γ ⊢[PRAAx] canonical (discarded P D d w) :=
  GaussianRationalFiniteSum.sum_canonical _ _ _

/-- `P(w) - T_d(w) = discarded`. -/
theorem truncation_difference (P D d w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] qsub (evaluate P w) (evaluate (truncatedTable P D d) w) ≐ discarded P D d w :=
  (qsub_congr (truncation_split P D d w hP hd) (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ (discarded_canonical P D d w))

/-! ### The discarded part from a wide cap -/

/-- A cap on the disk of integer radius `R` gives the cap on its boundary circle. -/
theorem wide_circle (P R A B : PTm n) (cap : Γ ⊢[PRAAx] diskCap P R one A B) :
    Γ ⊢[PRAAx] evaluatedCircle P (radiusPoint R one) A B := by
  unfold evaluatedCircle
  ipra_enter [hz] with [cap] using [subst_diskCap,subst_unitCircle,subst_radiusPoint]
  exact disk_cap_at _ _ _ _ _ _ cap
    (bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
      (bounded_product_one_right (le_refl one) (radius_bounded _ one (le_refl one))
        (GaussianRationalPowerAlgebra.unit_bounded (var 0) hz)))

/-- `i < D ∸ d` gives `d+1+i ≤ D`. -/
private theorem offset_le {i D d : PTm n} (hi : Γ ⊢[PRAAx] lt i (monus D d)) : Γ ⊢[PRAAx] le (succ d+i) D := by
  refine .orE (le_total d D) ?_ ?_
  · have split : (le d D :: Γ) ⊢[PRAAx] D ≐ d+monus D d := eq_add_of_le Prf.hyp0
    have h : (le d D :: Γ) ⊢[PRAAx] le (succ i) (monus D d) := hi.wk
    exact le_congr (by ipra_ring) split.eqSymm (add_le_add_left d h)
  · have bad : (le D d :: Γ) ⊢[PRAAx] le (succ i) zero :=
      le_congr (.eqRefl _) (Prf.hyp0 : (le D d :: Γ) ⊢[PRAAx] monus D d ≐ zero) hi.wk
    exact succ_ne_zero' _ ((monus_zero (succ i)).eqSymm.eqTrans bad)

/-- `1^k·A·r^k · (B·2^(d+1)) ≤ A · (R^k·B·1^k)` for `d+1 ≤ k` and `2r ≤ R`. -/
private theorem term_payment (A B r R d k : PTm n) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (hk : Γ ⊢[PRAAx] le (succ d) k) :
    Γ ⊢[PRAAx] le (pw one k*A*pw r k*(B*unit (succ d))) (A*(pw R k*B*pw one k)) := by
  have e1 := Order.pw_one_base (Γ := Γ) k
  have hpow : Γ ⊢[PRAAx] le (unit (succ d)) (pw two k) :=
    GaussianFactorBudget.power_monotone_length two (succ d) k Common.one_le_two hk
  have base : Γ ⊢[PRAAx] le (pw two k*pw r k) (pw R k) :=
    le_congr (pw_mul_bases two r k) (.eqRefl _) (pw_le_pw k hR)
  have chain : Γ ⊢[PRAAx] le (A*B*(unit (succ d)*pw r k)) (A*B*pw R k) :=
    mul_le_mul_left (A*B) (le_trans (mul_le_mul_right (pw r k) hpow) base)
  refine le_congr ?_ ?_ chain
  · exact (by ipra_ring : Γ ⊢[PRAAx] A*B*(unit (succ d)*pw r k) ≐ one*A*pw r k*(B*unit (succ d))).eqTrans
      (congrMul (congrMul (congrMul e1.eqSymm (.eqRefl A)) (.eqRefl _)) (.eqRefl _))
  · exact (by ipra_ring : Γ ⊢[PRAAx] A*B*pw R k ≐ A*(pw R k*B*one)).eqTrans
      (congrMul (.eqRefl A) (congrMul (.eqRefl _) e1.eqSymm))

private theorem discarded_term (P D d w A B r R i : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (circle : Γ ⊢[PRAAx] evaluatedCircle P (radiusPoint R one) A B) (hw : Γ ⊢[PRAAx] bounded w r one)
    (hi : Γ ⊢[PRAAx] lt i (monus D d)) :
    Γ ⊢[PRAAx] bounded (inst2 segmentBody i (GaussianRationalSumSegments.data (terms P D w) (succ d)))
      A (B*unit (succ d)) := by
  let k := succ d+i
  have hk : Γ ⊢[PRAAx] le k D := offset_le hi
  have hR1 : Γ ⊢[PRAAx] le one R := le_trans (Common.one_le_two_mul r hr) hR
  have read : Γ ⊢[PRAAx] inst2 segmentBody i (GaussianRationalSumSegments.data (terms P D w) (succ d)) ≐
      qmul (coefficient P D k) (power w k) :=
    (segment_body_at _ _ _).eqTrans (terms_lookup P D w k hk)
  have hc : Γ ⊢[PRAAx] canonical (coefficient P D k) := entry_canonical P D _ hP hcan (Common.monus_le_self _ _)
  have cb := coefficient_bound P D k R one A B hP (Common.lt_succ_of_le hk) hc hR1 (le_refl one) hB circle
  have pb := GaussianRationalReciprocal.bounded_power w r one k (le_refl one) hw
  have prod := bounded_product _ _ _ _ _ _ (positive_product _ _ (pw_one_le hR1 k) hB) (pw_one_le (le_refl one) k) cb pb
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product _ _ (pw_one_le hR1 k) hB)
        (pw_one_le (le_refl one) k)) (positive_product _ _ hB (unit_positive _))
      (term_payment A B r R d k hR (le_add_right _ _)) prod)

/-- `|discarded| ≤ (D-d)·A/(B·2^(d+1))` on `|w| ≤ r`, from the circle `|w| = R ≥ 2r`. -/
theorem discarded_bound (P D d w A B r R : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (circle : Γ ⊢[PRAAx] evaluatedCircle P (radiusPoint R one) A B) (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] bounded (discarded P D d w) (monus D d*A) (B*unit (succ d)) := by
  have each : Γ ⊢[PRAAx] termsBounded segmentBody (monus D d)
      (GaussianRationalSumSegments.data (terms P D w) (succ d)) A (B*unit (succ d)) := by
    unfold termsBounded
    ipra_enter [hi] with [hP,hcan,hB,hr,hR,circle,hw] using [subst_length,subst_terms,
      GaussianRationalSumSegments.subst_data,GaussianRationalSyntheticDivision.subst_canonicalCoefficients,
      subst_evaluatedCircle,subst_radiusPoint,subst_bounded,subst_unit]
    exact discarded_term _ _ _ _ _ _ _ _ (var 0) hP hcan hB hr hR circle hw hi
  exact sum_bound _ _ _ _ _ (positive_product _ _ hB (unit_positive _)) each

/-- **Truncation tail.** A cap `|P| ≤ A/B` on `|w| ≤ R`, `2r ≤ R`, gives
`|P(w) - T_d(w)| ≤ (D-d)·A/(B·2^(d+1))` on `|w| ≤ r`. -/
theorem truncation_tail (P D d w A B r R : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hd : Γ ⊢[PRAAx] le d D)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wide : Γ ⊢[PRAAx] diskCap P R one A B) (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate (truncatedTable P D d) w) (monus D d*A) (B*unit (succ d)) :=
  bound_congr (truncation_difference P D d w hP hd).eqSymm (.eqRefl _) (.eqRefl _)
    (discarded_bound P D d w A B r R hP hcan hB hr hR (wide_circle P R A B wide) hw)

/-! ### Cap and closeness of the truncated table -/

private theorem inner_point {w r R : PTm n} (hR : Γ ⊢[PRAAx] le (two*r) R)
    (hw : Γ ⊢[PRAAx] bounded w r one) : Γ ⊢[PRAAx] bounded w R one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_one
    (le_trans (le_congr (one_mul r) (.eqRefl _) (mul_le_mul_right r Common.one_le_two)) hR) hw

private theorem truncated_cap_point (P D d A B r R w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hd : Γ ⊢[PRAAx] le d D)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wide : Γ ⊢[PRAAx] diskCap P R one A B) (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] bounded (evaluate (truncatedTable P D d) w) (A+monus D d*A) B := by
  have hY := positive_product _ _ hB (unit_positive (Γ := Γ) (succ d))
  have tail := distance_symmetric _ _ _ _ hY (truncation_tail P D d w A B r R hP hcan hd hB hr hR wide hw)
  have hBY : Γ ⊢[PRAAx] le B (B*unit (succ d)) :=
    le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B (unit_positive _))
  have tail' := bounded_radius_mono_den hB hBY tail
  have capP := disk_cap_at _ _ _ _ _ _ wide (inner_point hR hw)
  exact bound_congr (GaussianRationalLinearProduct.add_sub_right _ _ (GaussianFieldTactics.evaluate_canonical _ _))
    (.eqRefl _) (.eqRefl _) (bounded_sum_same _ _ _ _ _ hB capP tail')

/-- **Cap of the truncation.** On `|w| ≤ r` the truncated table is at most `(A + (D-d)A)/B`. -/
theorem truncated_disk_cap (P D d A B r R : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hd : Γ ⊢[PRAAx] le d D)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wide : Γ ⊢[PRAAx] diskCap P R one A B) :
    Γ ⊢[PRAAx] diskCap (truncatedTable P D d) r one (A+monus D d*A) B := by
  unfold diskCap
  ipra_enter [hw] with [hP,hcan,hd,hB,hr,hR,wide] using [subst_length,subst_truncatedTable,subst_diskCap,
    GaussianRationalSyntheticDivision.subst_canonicalCoefficients]
  exact truncated_cap_point _ _ _ _ _ _ _ (var 0) hP hcan hd hB hr hR wide hw

/-- **Closeness of the truncation.** With the guard `(D-d)·A·2^e ≤ B·2^(d+1)`, the truncation
error is at most `2^-e` on `|w| ≤ r`. -/
theorem truncation_close (P D d w A B r R e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hd : Γ ⊢[PRAAx] le d D)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wide : Γ ⊢[PRAAx] diskCap P R one A B)
    (guard : Γ ⊢[PRAAx] le (monus D d*A*unit e) (B*unit (succ d))) (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate (truncatedTable P D d) w) one (unit e) :=
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ hB (unit_positive _)) (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm guard)
    (truncation_tail P D d w A B r R hP hcan hd hB hr hR wide hw)

/-! ### The change of centre of truncated tables -/

/-- `|w| ≤ 10/16` gives `|w| ≤ 1`. -/
theorem chart_point_unit {w : PTm n} (hw : Γ ⊢[PRAAx] bounded w (num 10) (num 16)) : Γ ⊢[PRAAx] bounded w one one :=
  bounded_radius_mono _ _ _ _ _ (le_of_eq_add (d := num 15) (by ipra_ring)) (le_refl one)
    (le_of_eq_add (d := num 6) (by ipra_ring)) hw

private theorem overlap_payment (e : PTm n) :
    Γ ⊢[PRAAx] le ((one+two+one)*unit e) (one*unit (succ (succ e))) := by
  have u1 : Γ ⊢[PRAAx] unit (succ e) ≐ unit e*two := pw_succ two e
  have u2 : Γ ⊢[PRAAx] unit (succ (succ e)) ≐ unit (succ e)*two := pw_succ two (succ e)
  exact le_of_eq_add (d := zero) ((congrMul (.eqRefl one) (u2.eqTrans (congrMul u1 (.eqRefl two)))).eqTrans
    (by ipra_ring))

private theorem half_payment (e : PTm n) : Γ ⊢[PRAAx] le (one*unit (succ (succ e))) (two*unit (succ e)) := by
  have u2 : Γ ⊢[PRAAx] unit (succ (succ e)) ≐ unit (succ e)*two := pw_succ two (succ e)
  exact le_of_eq_add (d := zero)
    ((by ipra_ring : Γ ⊢[PRAAx] two*unit (succ e) ≐ one*(unit (succ e)*two)+zero).eqTrans
      (congrAdd (congrMul (.eqRefl one) u2.eqSymm) (.eqRefl zero)))

/-- Three distances `2^-(e+2)`, `2^-(e+1)`, `2^-(e+2)` add to `2^-e`. -/
theorem three_step (a a' b' b e : PTm n)
    (h1 : Γ ⊢[PRAAx] distanceBounded a a' one (unit (succ (succ e))))
    (h2 : Γ ⊢[PRAAx] distanceBounded a' b' one (unit (succ e)))
    (h3 : Γ ⊢[PRAAx] distanceBounded b' b one (unit (succ (succ e)))) :
    Γ ⊢[PRAAx] distanceBounded a b one (unit e) := by
  have hu := unit_positive (Γ := Γ) (succ (succ e))
  have h2' := bounded_radius_mono _ _ _ two _ (unit_positive _) hu (half_payment e) h2
  have s := distance_triangle_same _ _ _ _ _ _ hu (distance_triangle_same _ _ _ _ _ _ hu h1 h2') h3
  exact bounded_radius_mono _ _ _ _ _ hu (unit_positive _) (overlap_payment e) s

/-- The truncation of `P` is within `2^-e` of `P` at every point of the unit disk. -/
def truncationClose (P D d e : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded (evaluate (Syn.shift P) (var 0)) (evaluate (truncatedTable (Syn.shift P) (Syn.shift D)
      (Syn.shift d)) (var 0)) one (unit (Syn.shift e)))
ipra_subst truncationClose [Syn.shift_subst,Syn.subst_shift]

theorem close_at (P D d e w : PTm n) (h : Γ ⊢[PRAAx] truncationClose P D d e) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate (truncatedTable P D d) w) one (unit e) := by
  ipra_elim h at w with [hw] using [truncationClose]

/-- The closeness on the unit disk from a cap on `|w| ≤ R`, `2 ≤ R`, and the guard. -/
theorem truncation_close_unit (P D d A B R e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hd : Γ ⊢[PRAAx] le d D)
    (hB : Γ ⊢[PRAAx] le one B) (hR : Γ ⊢[PRAAx] le (two*one) R) (wide : Γ ⊢[PRAAx] diskCap P R one A B)
    (guard : Γ ⊢[PRAAx] le (monus D d*A*unit e) (B*unit (succ d))) :
    Γ ⊢[PRAAx] truncationClose P D d e := by
  unfold truncationClose
  ipra_enter [hw] with [hP,hcan,hd,hB,hR,wide,guard] using [subst_length,subst_diskCap,subst_unit,
    GaussianRationalSyntheticDivision.subst_canonicalCoefficients]
  exact truncation_close _ _ _ (var 0) _ _ one _ _ hP hcan hd hB (le_refl one) hR wide guard hw

private theorem truncated_overlap_point (P' D' d' P D d e v : PTm n)
    (ov : Γ ⊢[PRAAx] chartOverlap P' P (succ e))
    (close' : Γ ⊢[PRAAx] truncationClose P' D' d' (succ (succ e)))
    (close : Γ ⊢[PRAAx] truncationClose P D d (succ (succ e)))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (truncatedTable P' D' d') (qmul (radiusPoint one (num 8)) v))
      (evaluate (truncatedTable P D d) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) := by
  have hu := unit_positive (Γ := Γ) (succ (succ e))
  have a := distance_symmetric _ _ _ _ hu (close_at _ _ _ _ _ close' (chart_point_unit (new_point_bound v hv)))
  have b := close_at _ _ _ _ _ close (chart_point_unit (old_point_bound v hv))
  exact three_step _ _ _ _ e a (overlap_at _ _ _ v ov hv) b

/-- **Overlap of truncations.** The change of centre of `P'`, `P` with error `2^-(e+1)` and
truncations within `2^-(e+2)` on the unit disk give the change of centre of the truncations with
error `2^-e`. -/
theorem truncated_overlap (P' D' d' P D d e : PTm n) (ov : Γ ⊢[PRAAx] chartOverlap P' P (succ e))
    (close' : Γ ⊢[PRAAx] truncationClose P' D' d' (succ (succ e)))
    (close : Γ ⊢[PRAAx] truncationClose P D d (succ (succ e))) :
    Γ ⊢[PRAAx] chartOverlap (truncatedTable P' D' d') (truncatedTable P D d) e := by
  unfold chartOverlap
  ipra_enter [hv] with [ov,close',close] using [subst_chartOverlap,subst_truncationClose,subst_truncatedTable,
    subst_unit]
  exact truncated_overlap_point _ _ _ _ _ _ _ (var 0) ov close' close hv

#print axioms truncation_split
#print axioms truncation_tail
#print axioms truncated_canonical
#print axioms truncated_disk_cap
#print axioms truncation_close_unit
#print axioms truncated_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermTruncation
