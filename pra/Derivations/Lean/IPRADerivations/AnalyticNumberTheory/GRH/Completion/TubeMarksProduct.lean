import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct

/-!
# The margin of an exact root product at a point at distance `e/F` from every root

`R` is a list of `N = length R` Gaussian rationals and `z` a point with `|z − R_i| ≥ e/F` for every
`i < N` (`TubeMarksNodes.factorsApart R z e F`; at a node of a side of a rectangle whose side lines
are at distance `e/S` from every root this is `TubeMarksNodes.left_side_apart`, … with `F = S`).

* `lower_weaken`: `|q| ≥ A/B` and `A'·B ≤ A·B'` give `|q| ≥ A'/B'`.
* `factors_lower`: `|∏_{i<N} (z − R_i)| ≥ e^N / F^N`
  (`GaussianRationalReconstruction.product R N z`), by quantifier-free induction on the number of
  factors with `GaussianRationalLowerBounds.product_lower`.
* `root_product_margin`: with `|leading| ≥ a/b`,
  `|leading · ∏_{i<N} (z − R_i)| ≥ a·e^N / (b·F^N)`.
* `root_polynomial_margin`: the same for the value at `z` of the coefficient list
  `scaled (reconstruct R N N) leading` (this is `ContourCountLogDerivative.rootPolynomial R N leading`).
* `returned_polynomial_margin`: the same for the polynomial `returnedPolynomial S bound t` of a
  successful split (`GaussianTaylorSplitCore`), with its root list `returnedRoots S bound t` and
  its leading coefficient `returnedLead S bound t`.
* `returned_lead_lower`: `|returnedLead S bound t| ≥ 1/rawDen (returnedLead S bound t)` for a
  successful split (the leading coefficient is a nonzero Gaussian rational).

This is the crude form: every root contributes the factor `e/F`, also the roots far from `z`. The
sharper form, in which only the roots within distance `1` of `z` contribute `e/F`, is not proved.

Hypotheses: `1 ≤ F`, `1 ≤ b`, the lower bound of the leading coefficient, `factorsApart` at the
point, and (for the split) the success tag `status S bound = 1`. Nothing else is assumed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qmul evaluate positive_product)
open GaussianRationalMetric (qsub squaredTolerance)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalProductWitness (normNumerator_congr)
open GaussianRationalReconstruction (reconstruct factors product factors_zero factors_succ
  product_evaluation subst_factors)
open GaussianRationalCoefficientScaling (scaled evaluation_linearity)
open GaussianTaylorSplitCore (status degree returnedLead returnedRoots returnedPolynomial
  returned_product_evaluation root_count success_lead lead_positive)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open scoped Fm

open private lower_one from
  IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
open private lower_of_raw_norm from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearance

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|q| ≥ A/B` and `A'/B' ≤ A/B` give `|q| ≥ A'/B'`. -/
theorem lower_weaken (q A B A' B' : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hB' : Γ ⊢[PRAAx] le one B') (hc : Γ ⊢[PRAAx] le (A'*B) (A*B'))
    (h : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx] lower q A' B' := by
  have first : Γ ⊢[PRAAx]
      RationalArgmin.rationalLE (squaredTolerance A' B') (squaredTolerance A B) := by
    apply GaussianRationalMetric.comparison_of_cleared _ _ _ _ (B'*B') (B*B)
      (positive_product _ _ hB' hB') (positive_product _ _ hB hB)
      (GaussianRationalMetric.squared_tolerance_represents A' B' hB')
      (GaussianRationalMetric.squared_tolerance_represents A B hB)
    exact le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul hc hc)
  exact RationalArgmin.transitive first h

/-! ## The product of the factors -/

private def factorsLaw (R N z e F k : PTm n) : Fm PTm n :=
  lower (factors R N z k) (pw e k) (pw F k)

ipra_subst factorsLaw [subst_ap2]

private theorem step (R N z e F k : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (ih : Γ ⊢[PRAAx] factorsLaw R N z e F k)
    (hk : Γ ⊢[PRAAx] lower (qsub z (entry R (monus N (succ k)))) e F) :
    Γ ⊢[PRAAx] factorsLaw R N z e F (succ k) :=
  lower_congr (factors_succ R N z k).eqSymm ((pw_succ e k).eqTrans (mul_comm _ _)).eqSymm
    ((pw_succ F k).eqTrans (mul_comm _ _)).eqSymm
    (product_lower _ _ _ _ _ _ hF (pw_one_le hF k) hk ih)

/-- **The product of factors at distance at least `e/F`**: `|∏_i (z − R_i)| ≥ e^N/F^N`,
`N = length R`. -/
theorem factors_lower (R z e F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] factorsApart R z e F) :
    Γ ⊢[PRAAx] lower (product R (length R) z) (pw e (length R)) (pw F (length R)) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      factorsApart (Syn.shift R) (Syn.shift z) (Syn.shift e) (Syn.shift F) := by
    simpa only [Fm.shift, Syn.shift, subst_factorsApart] using h.shift
  have hf := Order.shift_one_le hF
  have all : Γ ⊢[PRAAx] .all (le (var 0) (length (Syn.shift R)) ⟶
      factorsLaw (Syn.shift R) (length (Syn.shift R)) (Syn.shift z) (Syn.shift e) (Syn.shift F)
        (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_factorsLaw, subst_length]
    · exact .impI (lower_congr (factors_zero _ _ _).eqSymm (pw_zero _).eqSymm (pw_zero _).eqSymm
        lower_one)
    · exact .impI (step _ _ _ _ _ _ hf.wk.wk
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
        (factor_at _ _ _ _ _ hs.wk.wk (Common.monus_succ_lt _ _ Prf.hyp0)))
  have last : Γ ⊢[PRAAx] le (length R) (length R) ⟶
      factorsLaw R (length R) z e F (length R) := by
    simpa only [Fm.subst_imp, subst_le, subst_factorsLaw, subst_length, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using all.allE (length R)
  exact last.impE (le_refl _)

/-! ## The exact root product -/

/-- **The margin of the exact root product**: `|leading · ∏_i (z − R_i)| ≥ a·e^N/(b·F^N)`. -/
theorem root_product_margin (R leading z e F a b : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] lower leading a b)
    (h : Γ ⊢[PRAAx] factorsApart R z e F) :
    Γ ⊢[PRAAx] lower (qmul leading (product R (length R) z))
      (a*pw e (length R)) (b*pw F (length R)) :=
  product_lower _ _ _ _ _ _ hb (pw_one_le hF _) hl (factors_lower R z e F hF h)

/-- The same for the value of the coefficient list of `leading · ∏_i (X − R_i)`. -/
theorem root_polynomial_margin (R leading z e F a b : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] lower leading a b)
    (h : Γ ⊢[PRAAx] factorsApart R z e F) :
    Γ ⊢[PRAAx] lower (evaluate (scaled (reconstruct R (length R) (length R)) leading) z)
      (a*pw e (length R)) (b*pw F (length R)) :=
  lower_congr ((evaluation_linearity _ leading z).eqTrans
      (qmul_congr (.eqRefl _) (product_evaluation R (length R) z))).eqSymm (.eqRefl _) (.eqRefl _)
    (root_product_margin R leading z e F a b hF hb hl h)

/-- **The margin of the polynomial of a successful split** at a point at distance at least `e/F`
from every returned root. -/
theorem returned_polynomial_margin (S bound t z e F a b : PTm n)
    (hs : Γ ⊢[PRAAx] status S bound ≐ one) (hF : Γ ⊢[PRAAx] le one F)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] lower (returnedLead S bound t) a b)
    (h : Γ ⊢[PRAAx] factorsApart (returnedRoots S bound t) z e F) :
    Γ ⊢[PRAAx] lower (evaluate (returnedPolynomial S bound t) z)
      (a*pw e (length (returnedRoots S bound t))) (b*pw F (length (returnedRoots S bound t))) := by
  have hlen := root_count (Γ := Γ) S bound t hs
  have count : Γ ⊢[PRAAx] product (returnedRoots S bound t) (degree S bound) z ≐
      product (returnedRoots S bound t) (length (returnedRoots S bound t)) z := by
    ipra_congr (product (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (returnedRoots S bound t), hlen.eqSymm, .eqRefl z]
  exact lower_congr ((returned_product_evaluation S bound t z hs).eqTrans
      (qmul_congr (.eqRefl _) count)).eqSymm (.eqRefl _) (.eqRefl _)
    (root_product_margin _ _ z e F a b hF hb hl h)

/-- The leading coefficient of a successful split is at least the reciprocal of its raw
denominator in absolute value. -/
theorem returned_lead_lower (S bound t : PTm n) (hs : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] lower (returnedLead S bound t) one (rawDen (returnedLead S bound t)) :=
  lower_of_raw_norm _ (le_congr (.eqRefl _)
    (normNumerator_congr (success_lead S bound t hs)).eqSymm (lead_positive S bound hs))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksProduct
