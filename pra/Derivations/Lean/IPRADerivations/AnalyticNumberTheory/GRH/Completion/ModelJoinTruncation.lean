import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermProduct

/-!
# Truncating a germ table with the full ratio of the radii

`AnchorGermTruncation.truncation_tail` pays the discarded part of a table `P` (degree `D`,
truncated to the degree `d`) from a cap `|P| ≤ A/B` on `|w| ≤ R`: on `|w| ≤ r` with `2r ≤ R` the
tail is at most `(D−d)·A/(B·2^(d+1))`. The factor per degree is `1/2` whatever the ratio `R/r`.
The continuation truncates the germ of the next stage to the degree `d' = ⌊k/5⌋ ∸ 1` for the demand
`k` and asks the error `2^(−(k+4))` on the unit disk: with `1/2` per degree the guard
`(D−d')·A·2^(k+4) ≤ B·2^(d'+1)` cannot hold. With the cap on `|w| ≤ R` and `q·r ≤ R` the factor is
`1/q`:

* `term_payment_sharp`, `discarded_bound_sharp`, `truncation_tail_sharp`: on `|w| ≤ r`, `q·r ≤ R`,
  `1 ≤ q`: `|P(w) − T_d(w)| ≤ (D−d)·A/(B·q^(d+1))` (the Cauchy estimate on `|w| = R` makes the
  `k`-th discarded term at most `A/(B·q^k)`);
* `truncation_close_sharp`: with the guard `(D−d)·A·2^e ≤ B·q^(d+1)` and `q ≤ R` the truncation is
  within `2^-e` on the unit disk (`AnchorGermTruncation.truncationClose`);
* `product_overlap_sharp`: the change of centre of truncated products of germs of one degree
  (`AnchorGermProduct.truncatedProduct G H d d d`), the new pair of the low degree `d'` with the
  guard `d'·Ag·Ah·2^(e+2) ≤ q^(d'+1)`, the old pair of the degree `d` with the guard
  `d·Ag·Ah·2^(e+2) ≤ 2^(d+1)`, from the overlaps of the factors with error `2^-(e+1+k)`, the unit
  caps `B` with `2B ≤ 2^k`, and the caps `Ag`, `Ah` on `|w| ≤ R`, `q ≤ R`, `2 ≤ R`.

Not proved here: no mathematical input is assumed; the caps, the canonicity of the entries, the
order relations and the guards are hypotheses (named arguments).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (canonical evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPowerExpansion (terms terms_lookup subst_terms)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSumSegments (segmentBody segment_body_at)
open GaussianScalarExponentialProductTail (termsBounded sum_bound)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle subst_evaluatedCircle coefficient_bound)
open ChartDictionaryGerms (productTable product_table_length)
open AnchorGermTruncation (truncatedTable discarded truncation_difference wide_circle truncationClose
  truncated_overlap)
open AnchorGermProduct (truncatedProduct wide_product_cap product_close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The discarded part with the ratio `q` -/

private theorem entry_canonical (P D i : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hi : Γ ⊢[PRAAx] le i D) :
    Γ ⊢[PRAAx] canonical (entry P i) := by
  have hl : Γ ⊢[PRAAx] lt i (length P) := lt_congr (.eqRefl _) hP.eqSymm (Common.lt_succ_of_le hi)
  ipra_elim hcan at i with [hl] using [GaussianRationalSyntheticDivision.canonicalCoefficients]

/-- `i < D ∸ d` gives `d+1+i ≤ D`. -/
private theorem offset_le {i D d : PTm n} (hi : Γ ⊢[PRAAx] lt i (monus D d)) : Γ ⊢[PRAAx] le (succ d+i) D := by
  refine .orE (le_total d D) (by ipra_le! with [eq_add_of_le Prf.hyp0, hi.wk]) ?_
  exact succ_ne_zero' _ ((monus_zero (succ i)).eqSymm.eqTrans
    (le_congr (.eqRefl _) (Prf.hyp0 : (le D d :: Γ) ⊢[PRAAx] monus D d ≐ zero) hi.wk))

/-- `1^k·A·r^k · (B·q^(d+1)) ≤ A · (R^k·B·1^k)` for `d+1 ≤ k`, `1 ≤ q` and `q·r ≤ R`. -/
theorem term_payment_sharp (A B q r R d k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hR : Γ ⊢[PRAAx] le (q*r) R) (hk : Γ ⊢[PRAAx] le (succ d) k) :
    Γ ⊢[PRAAx] le (pw one k*A*pw r k*(B*pw q (succ d))) (A*(pw R k*B*pw one k)) := by
  refine le_congr ?_ ?_ (mul_le_mul_left (pw one k*A*B)
    (le_trans (mul_le_mul_right (pw r k) (GaussianFactorBudget.power_monotone_length q (succ d) k hq hk))
      (le_congr (pw_mul_bases q r k) (.eqRefl _) (pw_le_pw k hR)))) <;> ipra_ring

/-- `|discarded| ≤ (D-d)·A/(B·q^(d+1))` on `|w| ≤ r`, from the circle `|w| = R ≥ q·r`. -/
theorem discarded_bound_sharp (P D d w A B q r R : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P)
    (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r)
    (hR : Γ ⊢[PRAAx] le (q*r) R)
    (circle : Γ ⊢[PRAAx] evaluatedCircle P (radiusPoint R one) A B) (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] bounded (discarded P D d w) (monus D d*A) (B*pw q (succ d)) := by
  refine sum_bound _ _ _ _ _ (positive_product _ _ hB (pw_one_le hq _)) ?_
  unfold termsBounded
  ipra_enter [hi] with [hP,hcan,hB,hq,hr,hR,circle,hw] using [subst_length,subst_terms,
    GaussianRationalSumSegments.subst_data,GaussianRationalSyntheticDivision.subst_canonicalCoefficients,
    subst_evaluatedCircle,subst_radiusPoint,subst_bounded]
  have hk := offset_le hi; have hR1 := le_trans (positive_product _ _ hq hr) hR
  refine bound_congr ((segment_body_at _ _ _).eqTrans (terms_lookup _ _ _ _ hk)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ ?_ (positive_product _ _ hB (pw_one_le hq _)) ?_
      (bounded_product _ _ _ _ _ _ (positive_product _ _ (pw_one_le hR1 _) hB) (pw_one_le (le_refl one) _)
        (coefficient_bound _ _ _ _ one _ _ hP (Common.lt_succ_of_le hk)
          (entry_canonical _ _ _ hP hcan (Common.monus_le_self _ _)) hR1 (le_refl one) hB circle)
        (GaussianRationalReciprocal.bounded_power _ _ one _ (le_refl one) hw)))
  · exact positive_product _ _ (positive_product _ _ (pw_one_le hR1 _) hB) (pw_one_le (le_refl one) _)
  · exact term_payment_sharp _ _ _ _ _ _ _ hq hR (le_add_right _ _)

/-- **Truncation tail with the ratio `q`.** A cap `|P| ≤ A/B` on `|w| ≤ R`, `q·r ≤ R`, gives
`|P(w) - T_d(w)| ≤ (D-d)·A/(B·q^(d+1))` on `|w| ≤ r`. -/
theorem truncation_tail_sharp (P D d w A B q r R : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hd : Γ ⊢[PRAAx] le d D)
    (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r)
    (hR : Γ ⊢[PRAAx] le (q*r) R)
    (wide : Γ ⊢[PRAAx] diskCap P R one A B) (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate (truncatedTable P D d) w) (monus D d*A)
      (B*pw q (succ d)) :=
  bound_congr (truncation_difference P D d w hP hd).eqSymm (.eqRefl _) (.eqRefl _)
    (discarded_bound_sharp P D d w A B q r R hP hcan hB hq hr hR (wide_circle P R A B wide) hw)

/-- **Closeness of the truncation on the unit disk**, with the guard `(D−d)·A·2^e ≤ B·q^(d+1)`. -/
theorem truncation_close_sharp (P D d A B q R e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hcan : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P) (hd : Γ ⊢[PRAAx] le d D)
    (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] le one q) (hR : Γ ⊢[PRAAx] le (q*one) R)
    (wide : Γ ⊢[PRAAx] diskCap P R one A B)
    (guard : Γ ⊢[PRAAx] le (monus D d*A*unit e) (B*pw q (succ d))) :
    Γ ⊢[PRAAx] truncationClose P D d e := by
  unfold truncationClose
  ipra_enter [hw] with [hP,hcan,hd,hB,hq,hR,wide,guard] using [subst_length,subst_diskCap,subst_unit,
    GaussianRationalSyntheticDivision.subst_canonicalCoefficients]
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hB (pw_one_le hq _)) (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm guard)
    (truncation_tail_sharp _ _ _ (var 0) _ _ _ one _ hP hcan hd hB hq (le_refl one) hR wide hw)

/-! ### The change of centre of truncated products -/

/-- **Overlap of truncated products, the new pair of a low degree.** -/
theorem product_overlap_sharp (G' H' d' G H d B k e q R Ag Ah : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ d') (hH' : Γ ⊢[PRAAx] length H' ≐ succ d')
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (capG' : Γ ⊢[PRAAx] diskCap G' one one B one) (capH : Γ ⊢[PRAAx] diskCap H one one B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (succ e+k)) (ovH : Γ ⊢[PRAAx] chartOverlap H' H (succ e+k))
    (hq : Γ ⊢[PRAAx] le one q) (hqR : Γ ⊢[PRAAx] le (q*one) R) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideG' : Γ ⊢[PRAAx] diskCap G' R one Ag one) (wideH' : Γ ⊢[PRAAx] diskCap H' R one Ah one)
    (wideG : Γ ⊢[PRAAx] diskCap G R one Ag one) (wideH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (guard' : Γ ⊢[PRAAx] le (monus (d'+d') d'*(Ag*Ah)*unit (succ (succ e))) ((one*one)*pw q (succ d')))
    (guard : Γ ⊢[PRAAx] le (monus (d+d) d*(Ag*Ah)*unit (succ (succ e))) ((one*one)*unit (succ d))) :
    Γ ⊢[PRAAx] chartOverlap (truncatedProduct G' H' d' d' d') (truncatedProduct G H d d d) e :=
  truncated_overlap _ (d'+d') d' _ (d+d) d e
    (ChartDictionaryGerms.product_overlap G' H' d' d' G H d d B k (succ e) hG' hH' hG hH capG' capH hB
      ovG ovH)
    (truncation_close_sharp (productTable G' H' d' d') (d'+d') d' (Ag*Ah) (one*one) q R (succ (succ e))
      (product_table_length G' H' d' d') (GaussianRationalPolynomialProduct.product_canonical G' H' d' d')
      (le_add_right d' d') (positive_product _ _ (le_refl one) (le_refl one)) hq hqR
      (wide_product_cap G' H' d' d' R Ag Ah one one hG' hH' (le_refl one) (le_refl one) wideG' wideH')
      guard')
    (product_close G H d d d (succ (succ e)) R Ag Ah one one hG hH (le_add_right d d) (le_refl one)
      (le_refl one) hR wideG wideH guard)

#print axioms truncation_tail_sharp
#print axioms truncation_close_sharp
#print axioms product_overlap_sharp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinTruncation
