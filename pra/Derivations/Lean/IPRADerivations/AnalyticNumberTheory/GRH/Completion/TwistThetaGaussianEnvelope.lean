import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.PowerTactics

/-! A finite rational Gaussian weight and the two bounds for power interpolation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveExponentialTermBound (actual_positive_fraction original_monomial_lower)
open GaussianPositiveExponentialProduct (positive_scalar_sum)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open GaussianRationalHorner (represents represents_congr)
open RationalGaussianEmbedding (axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev taylor (a b K : PTm n) : PTm n := scalarSum (radiusPoint a b) K
private abbrev taylorNum (a b K : PTm n) : PTm n := numerator (fstT (taylor a b K))
private abbrev taylorDen (a b K : PTm n) : PTm n := denominatorOf (fstT (taylor a b K))

/-- The real numerator of the positive Taylor sum and its positive denominator
are exchanged to form the reciprocal. Here A/B is the theta argument and
U/V is the Gaussian parameter. -/
def weightNumerator (A B U V j K : PTm n) : PTm n :=
  pw A j * taylorDen (U*(A*A)) (V*(B*B)) K

def weightDenominator (A B U V j K : PTm n) : PTm n :=
  pw B j * taylorNum (U*(A*A)) (V*(B*B)) K

private theorem taylor_represents (a b K : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] represents (taylor a b K) (radiusNumerator (taylorNum a b K)) (taylorDen a b K) := by
  let s := taylor a b K
  have hs := positive_scalar_sum _ K (actual_positive_fraction a b hb)
  have can := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) scalarBody (succ K) (radiusPoint a b)
  have axis := (GaussianTranslatedNonconstant.recode_eq s can).eqSymm.eqTrans (axis_roundtrip s hs.andE₁)
  exact represents_congr axis.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
    (embed_from_representation _ _ _ (natural_representation _ hs.andE₂))

private theorem term_cleared (a b K j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] le (pw a j*taylorDen a b K) ((fact j*pw b j)*taylorNum a b K) := by
  let N := taylorNum a b K
  let D := taylorDen a b K
  have h := GaussianRationalLowerBounds.lower_to_cleared (taylor a b K) (radiusNumerator N) D (pw a j)
    (fact j*pw b j) (RationalArgmin.denominator_positive (fstT (taylor a b K)))
    (by ipra_pos [GaussianRationalPolynomialExponential.factorial_positive (Γ := Γ) j, hb])
    (taylor_represents a b K hb) (original_monomial_lower a b j K hb hj)
  ipra_rw [radius_numerator_norm N] at h
  exact Common.le_of_sq_le (le_congr (by ipra_ring) (by ipra_ring) h)

private theorem taylor_constant (a b K : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (taylorDen a b K) (taylorNum a b K) := by
  have h := term_cleared a b K zero hb (zero_le K)
  ipra_rw [pw_zero a, fact_zero zero, pw_zero b] at h
  ipra_le! with [h]

private theorem taylor_quadratic (a b K : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le two K) :
    Γ ⊢[PRAAx] le ((a*a)*taylorDen a b K) ((two*(b*b))*taylorNum a b K) := by
  have h := term_cleared a b K two hb hK
  ipra_rw [fact_succ one zero, fact_succ zero zero, fact_zero zero, one_mul] at h
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) h

private theorem quartic_bound (A B U V K : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le (two*V) U) (hK : Γ ⊢[PRAAx] le two K) :
    Γ ⊢[PRAAx] le (pw A (num 4)*taylorDen (U*(A*A)) (V*(B*B)) K)
      (pw B (num 4)*taylorNum (U*(A*A)) (V*(B*B)) K) := by
  let a := U*(A*A)
  let b := V*(B*B)
  let N := taylorNum a b K
  let D := taylorDen a b K
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos [hV, hB]
  have spread := mul_le_mul_right (pw A (num 4)*D)
    (Common.mul_le_mul hc (by ipra_le! with [hc] : Γ ⊢[PRAAx] le V U))
  have lower : Γ ⊢[PRAAx] le (((two*V)*V)*(pw A (num 4)*D)) ((a*a)*D) :=
    le_congr (.eqRefl _) (by ipra_pow_eq using [a]) spread
  have upper : Γ ⊢[PRAAx] le ((a*a)*D) (((two*V)*V)*(pw B (num 4)*N)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq using [b]) (taylor_quadratic a b K hb hK)
  exact Common.mul_cancel_le (by ipra_pos [hV] : Γ ⊢[PRAAx] le one ((two*V)*V)) (le_trans lower upper)

private theorem compare_power (A B N D e r : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h0 : Γ ⊢[PRAAx] le D N) (hr : Γ ⊢[PRAAx] le (pw A r*D) (pw B r*N))
    (he : Γ ⊢[PRAAx] le e r) : Γ ⊢[PRAAx] le (pw A e*D) (pw B e*N) := by
  ipra_rcases lt_or_le B A as large | small with [hB, h0, hr, he]
  · let t := monus r e
    have split := eq_add_of_le he
    have powers : lt B A :: Γ ⊢[PRAAx] le (pw B t) (pw A t) := by ipra_pow_le with [le_of_lt large]
    have expanded : lt B A :: Γ ⊢[PRAAx] le (pw A t*(pw A e*D)) (pw B t*(pw B e*N)) :=
      le_congr (by ipra_pow_eq with [split]) (by ipra_pow_eq with [split]) hr
    exact Common.mul_cancel_le (pw_one_le hB t)
      (le_trans (mul_le_mul_right (pw A e*D) powers) expanded)
  · exact Common.mul_le_mul (by ipra_pow_le with [small]) h0

/-- The finite rational weight has positive denominator, is at most one, and
remains at most one after multiplication by (A/B)^2. The two orders are
exactly the cleared inputs of WeightPowerInterpolation.interpolate. -/
theorem envelope (A B U V j K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hV : Γ ⊢[PRAAx] le one V) (hc : Γ ⊢[PRAAx] le (two*V) U)
    (hj : Γ ⊢[PRAAx] le j one) (hK : Γ ⊢[PRAAx] le two K) :
    let C := weightNumerator A B U V j K
    let D := weightDenominator A B U V j K
    Γ ⊢[PRAAx] le one D ⋏ (le C D ⋏ le (A*A*C) (B*B*D)) := by
  intro C D
  let a := U*(A*A)
  let b := V*(B*B)
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos [hV, hB]
  have zeroth := taylor_constant a b K hb
  have fourth := quartic_bound A B U V K hV hB hc hK
  have positive := le_trans (RationalArgmin.denominator_positive (Γ := Γ) (fstT (taylor a b K))) zeroth
  have unit := compare_power A B _ _ j (num 4) hB zeroth fourth (le_trans hj (by ipra_le 3))
  refine .andI (by ipra_pos [hB, positive]) (.andI unit ?_)
  have square := compare_power A B _ _ (two+j) (num 4) hB zeroth fourth (by ipra_le! with [hj])
  dsimp only [C, D, weightNumerator, weightDenominator]
  exact le_congr (by ipra_pow_eq using [a, b]) (by ipra_pow_eq using [a, b]) square

/-- The same squared-exponential bound pays a cubic multiplier for either
parity. Multiplying the time weight by time still leaves inverse-square
decay at the right edge. -/
theorem cubic_envelope (A B U V j K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hV : Γ ⊢[PRAAx] le one V) (hc : Γ ⊢[PRAAx] le (two*V) U)
    (hj : Γ ⊢[PRAAx] le j one) (hK : Γ ⊢[PRAAx] le two K) :
    Γ ⊢[PRAAx] le (pw A (num 3)*weightNumerator A B U V j K)
      (pw B (num 3)*weightDenominator A B U V j K) := by
  let a := U*(A*A)
  let b := V*(B*B)
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [hV, hB] using [b]
  have zeroth := taylor_constant a b K hb
  have fourth := quartic_bound A B U V K hV hB hc hK
  have cubic := compare_power A B _ _ (num 3+j) (num 4) hB zeroth fourth (by ipra_le! with [hj])
  dsimp only [weightNumerator, weightDenominator]
  exact le_congr (by ipra_pow_eq using [a, b]) (by ipra_pow_eq using [a, b]) cubic

/-- The degree-six positive Taylor term pays inverse-eleventh decay
for the parity-one finite Gaussian weight. -/
theorem parity_one_eleventh_envelope (A B U V K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hPi : Γ ⊢[PRAAx] le V U) (hK : Γ ⊢[PRAAx] le (num 6) K) :
    Γ ⊢[PRAAx] le (pw A (num 11)*weightNumerator A B U V one K)
      ((fact (num 6)*pw B (num 11))*weightDenominator A B U V one K) := by
  dsimp only [weightNumerator, weightDenominator]
  refine Common.mul_cancel_le (pw_one_le hV (num 6)) ?_
  have h1 := term_cleared (U*(A*A)) (V*(B*B)) K (num 6) (by ipra_pos [hB, hV]) hK
  refine le_trans ?_ (le_trans h1 ?_)
  · ipra_pow_le with [hPi]
  · ipra_pow_le

/-- Interpolate the degree-six term with the constant term. The
resulting inverse-eleventh-power bound covers either input parity. -/
theorem eleventh_envelope (A B U V j K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hPi : Γ ⊢[PRAAx] le V U) (hj : Γ ⊢[PRAAx] le j one) (hK : Γ ⊢[PRAAx] le (num 6) K) :
    Γ ⊢[PRAAx] le (pw A (num 11)*weightNumerator A B U V j K)
      ((fact (num 6)*pw B (num 11))*weightDenominator A B U V j K) := by
  let a := U*(A*A)
  let b := V*(B*B)
  let N := taylorNum a b K
  let D := taylorDen a b K
  let C : PTm n := fact (num 6)
  have zeroBound : Γ ⊢[PRAAx] le D (C*N) :=
    le_trans (taylor_constant a b K (by ipra_pos with [hV, hB] using [b]))
      (le_congr (one_mul N) (.eqRefl _)
        (mul_le_mul_right N (GaussianRationalPolynomialExponential.factorial_positive _)))
  have top : Γ ⊢[PRAAx] le (pw A (num 12)*D) (pw B (num 12)*(C*N)) :=
    le_congr (by ipra_pow_eq using [D, a, b, weightNumerator])
      (by ipra_pow_eq using [C, N, a, b, weightDenominator])
      (parity_one_eleventh_envelope A B U V K hB hV hPi hK)
  have middle := compare_power A B (C*N) D (num 11+j) (num 12) hB zeroBound top (by ipra_le! with [hj])
  exact le_congr (by ipra_pow_eq using [D, a, b, weightNumerator])
    (by ipra_pow_eq using [C, N, a, b, weightDenominator]) middle

#print axioms eleventh_envelope
#print axioms parity_one_eleventh_envelope
#print axioms envelope
#print axioms cubic_envelope

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianEnvelope
