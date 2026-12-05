import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderComputedQuotientTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedChart
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderShiftedQuotientJet

/-! A Taylor truncation at an arbitrary rational center in the half disk.
The increment has its own radius and the bound retains its exact power. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalQuotientTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (evaluate qadd qmul qzero canonical positive_product horner_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal subst_reciprocal power power_zero)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianRationalTranslation (translated evaluate_congr constant_coefficient ascending_constant)
open GaussianRationalPolynomialDilation (dilated_lookup dilated_canonical)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalQuotientPerturbation (quotient)
open PrimeRemainderNormalizedChart (normalized normalized_length normalized_coefficients normalized_evaluation)
open PrimeRemainderShiftedQuotientJet (shiftDenominator shifted_denominator_lower)
open PrimeRemainderComputedQuotientTail (quotientTable quotient_table_length quotient_table_bounds computed_quotient_tail tableCap tailCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_congr {p p' q q' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] quotient p q ≐ quotient p' q' := by
  have e : Γ ⊢[PRAAx] reciprocal q ≐ reciprocal q' := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [hq] using [subst_reciprocal]
  exact qmul_congr hp e

private theorem center_coefficient (C d z : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (normalized C d z one) d zero ≐ evaluate C z := by
  let T := translated C d z
  let r : PTm n := radiusPoint one two
  have atD : Γ ⊢[PRAAx] entry (normalized C d z one) d ≐ qmul (entry T d) (power r (monus d d)) :=
    dilated_lookup T d r d (le_refl d)
  have base : Γ ⊢[PRAAx] power r (monus d d) ≐ GaussianRationalReciprocal.qone :=
    (congrAp2 GaussianRationalReciprocal.powerF (monus_self d) (.eqRefl r)).eqTrans (power_zero r)
  have v := (qmul_congr (constant_coefficient C d z) base).eqTrans
    (GaussianReciprocalHorner.qmul_one_right (evaluate C z) (horner_canonical _ _ _))
  exact (exponent_inside (normalized C d z one) d zero (zero_le d)).eqTrans
    ((entry_congr (.eqRefl _) (monus_zero d)).eqTrans (atD.eqTrans v))

private theorem center_value (C d z : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] evaluate (normalized C d z one) qzero ≐ evaluate C z :=
  (normalized_evaluation C d z one qzero hl).eqTrans
    (evaluate_congr (.eqRefl C) ((qadd_congr (.eqRefl z) (qmul_zero_right _)).eqTrans
      (GaussianRationalLinearProduct.qadd_zero_right z hz)))

def localTable (P Q dP dQ z K : PTm n) : PTm n :=
  quotientTable (normalized P dP z one) (normalized Q dQ z one) dP dQ K

theorem local_table_length (P Q dP dQ z K : PTm n) :
    Γ ⊢[PRAAx] length (localTable P Q dP dQ z K) ≐ succ (pred (succ K)) :=
  quotient_table_length _ _ _ _ _

/-- The coefficient cap at any paid local center uses only the
original coefficient majorant, center separation and Taylor order. -/
theorem local_table_bounds (P Q dP dQ z M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (halfZ : Γ ⊢[PRAAx] bounded z one two)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q z) one D)
    (kp : Γ ⊢[PRAAx] le K dP) (kq : Γ ⊢[PRAAx] le K dQ) :
    Γ ⊢[PRAAx] coefficientBounds (localTable P Q dP dQ z K) (tableCap (M*two) D K) :=
  quotient_table_bounds _ _ dP dQ (M*two) D K (normalized_length _ _ _ _) (normalized_length _ _ _ _)
    (normalized_coefficients P dP z M one lp halfZ hp)
    (normalized_coefficients Q dQ z M one lq halfZ hq) kp kq hD
    (lower_congr (center_coefficient Q dQ z).eqSymm (.eqRefl _) (.eqRefl _) h0)

def localThreshold (M D : PTm n) : PTm n := shiftDenominator (M*two) D

def localTailCap (M D K A : PTm n) : PTm n := tailCap (M*two) D (two*D) K A

private theorem normalized_floor (Q d z v M D : PTm n)
    (lq : Γ ⊢[PRAAx] length Q ≐ succ d) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hz : Γ ⊢[PRAAx] canonical z) (halfZ : Γ ⊢[PRAAx] bounded z one two)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q z) one D)
    (hv : Γ ⊢[PRAAx] canonical v) (small : Γ ⊢[PRAAx] bounded v one (localThreshold M D)) :
    Γ ⊢[PRAAx] lower (evaluate (normalized Q d z one) v) one (two*D) := by
  let Y := normalized Q d z one
  have len : Γ ⊢[PRAAx] length Y ≐ succ d := normalized_length _ _ _ _
  have b : Γ ⊢[PRAAx] coefficientBounds Y (M*two) := normalized_coefficients Q d z M one lq halfZ hq
  have cy : Γ ⊢[PRAAx] lower (evaluate Y qzero) one D :=
    lower_congr (center_value Q d z lq hz).eqSymm (.eqRefl _) (.eqRefl _) h0
  have floor := shifted_denominator_lower Y d v (M*two) D len b hD cy hv small
  have atV : Γ ⊢[PRAAx] exponentCoefficient (translated Y d v) d zero ≐ evaluate Y v :=
    (exponent_inside _ _ _ (zero_le _)).eqTrans (ascending_constant Y d v)
  exact lower_congr atV (.eqRefl _) (.eqRefl _) floor

/-- An original denominator with floor 1/D at the Taylor center retains
floor 1/(2D) at every paid fine displacement. -/
theorem local_denominator_floor (Q d z v M D : PTm n)
    (lq : Γ ⊢[PRAAx] length Q ≐ succ d) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hz : Γ ⊢[PRAAx] canonical z) (halfZ : Γ ⊢[PRAAx] bounded z one two)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q z) one D)
    (hv : Γ ⊢[PRAAx] canonical v) (small : Γ ⊢[PRAAx] bounded v one (localThreshold M D)) :
    Γ ⊢[PRAAx] lower (evaluate Q (qadd z (qmul (radiusPoint one two) v))) one (two*D) :=
  lower_congr (normalized_evaluation Q d z one v lq) (.eqRefl _) (.eqRefl _)
    (normalized_floor Q d z v M D lq hq hz halfZ hD h0 hv small)

/-- The table's variable v corresponds to physical displacement v/2 in the
given chart. Neither the table nor the Taylor center depends on the fine
radius A/R used for this evaluation. -/
theorem local_quotient_tail (P Q dP dQ z K v M D A R : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hz : Γ ⊢[PRAAx] canonical z) (halfZ : Γ ⊢[PRAAx] bounded z one two)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q z) one D)
    (kp : Γ ⊢[PRAAx] le K dP) (kq : Γ ⊢[PRAAx] le K dQ)
    (hR : Γ ⊢[PRAAx] le one R) (hv : Γ ⊢[PRAAx] canonical v)
    (dv : Γ ⊢[PRAAx] bounded v A R) (pay : Γ ⊢[PRAAx] le (A*localThreshold M D) R) :
    let w := qadd z (qmul (radiusPoint one two) v)
    Γ ⊢[PRAAx] distanceBounded (quotient (evaluate P w) (evaluate Q w)) (evaluate (localTable P Q dP dQ z K) v)
      (localTailCap M D K A) (pw R (succ K)) := by
  intro w
  let X := normalized P dP z one
  let Y := normalized Q dQ z one
  let H := localThreshold M D
  have h2 : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have h2D := positive_product two D h2 hD
  have twoH : Γ ⊢[PRAAx] le two H := by
    have num : Γ ⊢[PRAAx] le two (num 8) := le_of_eq_add (d := num 6) (by ipra_ring)
    exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (Common.mul_le_mul num hD) (Common.one_le_succ (M*two)))
  have hH := le_trans h2 twoH
  have small : Γ ⊢[PRAAx] bounded v one H := bounded_radius_mono _ _ _ _ _ hR hH
    (le_congr (.eqRefl _) (one_mul R).eqSymm pay) dv
  have halfV : Γ ⊢[PRAAx] bounded v one two := bounded_radius_mono_den h2 twoH small
  have lx : Γ ⊢[PRAAx] length X ≐ succ dP := normalized_length _ _ _ _
  have ly : Γ ⊢[PRAAx] length Y ≐ succ dQ := normalized_length _ _ _ _
  have bx : Γ ⊢[PRAAx] coefficientBounds X (M*two) := normalized_coefficients P dP z M one lp halfZ hp
  have by' : Γ ⊢[PRAAx] coefficientBounds Y (M*two) := normalized_coefficients Q dQ z M one lq halfZ hq
  have c0 : Γ ⊢[PRAAx] lower (exponentCoefficient Y dQ zero) one D :=
    lower_congr (center_coefficient Q dQ z).eqSymm (.eqRefl _) (.eqRefl _) h0
  have evalFloor := normalized_floor Q dQ z v M D lq hq hz halfZ hD h0 hv small
  have value := computed_quotient_tail X Y dP dQ K v (M*two) D (two*D) A R lx ly bx by'
    (dilated_canonical _ _ _) kp kq hD h2D c0 evalFloor hR halfV dv
  have numAt := normalized_evaluation P dP z one v lp
  have denAt := normalized_evaluation Q dQ z one v lq
  exact distance_congr (quotient_congr numAt denAt) (.eqRefl _) (.eqRefl _) (.eqRefl _) value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalQuotientTail
