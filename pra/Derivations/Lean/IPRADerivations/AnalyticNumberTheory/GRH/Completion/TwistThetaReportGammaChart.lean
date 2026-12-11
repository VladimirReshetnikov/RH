import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaStripChart
import IPRADerivations.Analysis.Gamma.Names.Input.GaussianGammaEncodingRescaling
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! Match the Gamma strip parameter with the rational query at a
report vertex of real part between one half and two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportGammaChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_scale)
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code scale eval_re_code eval_im_code)
open GaussianRationalHorner (ofGaussian)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale)
open TwistChoiceCount (gammaExponent)
open TwistThetaGammaStripChart (numerator denominator factorSample factorGammaClock factorScaleClock factorHeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The translation from coordinate i/S to the strip convention
one half plus its nonnegative horizontal offset. -/
def stripOffset (S i : PTm n) : PTm n := monus (two*i) S

def stripDenominator (S : PTm n) : PTm n := two*S

def stripOrdinate (B : ZT n) : ZT n := ZT.ofNat two*B

def queryNumerator (S i e : PTm n) (B : ZT n) : PTm n :=
  code (ZT.ofNat (i+e*S)) B

/-- The signed ordinate numerator used by the original centered vertex. -/
def reportOrdinate (S T j : PTm n) : ZT n := ⟨j,S*T⟩

theorem report_ordinate_bound (S T j : PTm n)
    (top : Γ ⊢[PRAAx] le j (two*(S*T))) :
    Γ ⊢[PRAAx] le (zabs (reportOrdinate S T j)) (T*S) := by
  let U := S*T
  suffices h : Γ ⊢[PRAAx] le (ad j U) U from le_congr (.eqRefl _) (mul_comm S T) h
  unfold ad
  ipra_rcases (le_total j U) as below | above with [top]
  · have read := (congrAdd below (.eqRefl (monus U j))).eqTrans (zero_add _)
    exact le_congr read.eqSymm (.eqRefl _) (Common.monus_le_self U j)
  · have small : _ ⊢[PRAAx] le j (U+U) := le_congr (.eqRefl _) (by unfold U; ipra_ring) top
    have read := (congrAdd (.eqRefl (monus j U)) above).eqTrans (add_zero _)
    exact le_congr read.eqSymm (.eqRefl _) (Order.monus_le_of_le_add small)

/-- The compiled Gamma parameter really is the half-shift of the
untranslated rational report vertex. -/
theorem gamma_parameter_at_query (S i e : PTm n) (B : ZT n)
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) :
    Γ ⊢[PRAAx] ofGaussian (numerator (stripOffset S i) (stripDenominator S) e (stripOrdinate B))
      (denominator (stripDenominator S)) ≐ ofGaussian (queryNumerator S i e B) (two*S) := by
  let z := numerator (stripOffset S i) (stripDenominator S) e (stripOrdinate B)
  let w := queryNumerator S i e B
  let D := denominator (stripDenominator S)
  let E := two*S
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hS] using [E]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hS] using [D, denominator, stripDenominator]
  have offset : Γ ⊢[PRAAx] two*i ≐ S+stripOffset S i := eq_add_of_le left
  have re : Γ ⊢[PRAAx] stripDenominator S+two*stripOffset S i+two*(e*stripDenominator S)
      ≐ num 4*(i+e*S) := by
    unfold stripDenominator
    ipra_lc -2*natEq offset
  have geometry : Γ ⊢[PRAAx] equal z (scale (num 4) w) := by
    apply equal_of_values
    · simp only [z,w,numerator,TwistThetaGammaStripChart.realNumerator,queryNumerator,eval_re_code,re_scale,
        ZT.toZ_ofNat]
      rw [natEq re]
      ipra_simps
    · simp only [z,w,numerator,stripOrdinate,queryNumerator,eval_im_code,im_scale]
      ipra_simps
      ring
  have norm := GaussianGammaFiniteValueProperness.fraction_equal z (scale (num 4) w) D hD geometry
  exact norm.eqTrans
    (GaussianGammaEncodingRescaling.fraction_rescale w E (num 4) hE (by ipra_pos))

/-- On the actual report rectangle the literal Gamma observation
supplies the lower bound used in the detector margin. -/
theorem gamma_floor_at_query (S i T h e p r : PTm n) (B : ZT n)
    (hS : Γ ⊢[PRAAx] le one S) (right : Γ ⊢[PRAAx] le i (two*S))
    (vertical : Γ ⊢[PRAAx] le (zabs B) (T*S)) (parity : Γ ⊢[PRAAx] le e one)
    (height : Γ ⊢[PRAAx] le (factorHeight T) h)
    (hp : Γ ⊢[PRAAx] le (factorGammaClock T (stripOffset S i) (stripDenominator S) e (stripOrdinate B)) p)
    (hr : Γ ⊢[PRAAx] le (factorScaleClock T (stripOffset S i) (stripDenominator S) e (stripOrdinate B)) r) :
    Γ ⊢[PRAAx] lower (factorSample T (stripOffset S i) (stripDenominator S) e (stripOrdinate B) p r)
      one (unit (gammaExponent h)) := by
  let D := stripDenominator S
  let A := stripOffset S i
  let V := stripOrdinate B
  have den : Γ ⊢[PRAAx] le one D := by ipra_pos with [hS] using [D, stripDenominator]
  have cap : Γ ⊢[PRAAx] le A (num 3*S) :=
    Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two right))
  have hor : Γ ⊢[PRAAx] le (two*A) (num 3*D) :=
    le_congr (.eqRefl _) (by unfold D stripDenominator; ipra_ring) (mul_le_mul_left two cap)
  have ver : Γ ⊢[PRAAx] le (zabs V) (T*D) :=
    le_congr (zabs_scale two B).eqSymm (by unfold D stripDenominator; ipra_ring)
      (mul_le_mul_left two vertical)
  have floor := TwistThetaGammaStripChart.factor_at_strip T A D e V p r den hor ver parity hp hr
  have exponents : Γ ⊢[PRAAx] le (gammaExponent (factorHeight T)) (gammaExponent h) :=
    add_le_add_left (num 8) (mul_le_mul_left (num 5) (Common.mul_le_mul height height))
  have U := unit_positive (Γ := Γ) (gammaExponent (factorHeight T))
  have Vpos := unit_positive (Γ := Γ) (gammaExponent h)
  exact lower_mono _ one _ one _ U Vpos
    (mul_le_mul_left one (GaussianExponentialReference.unit_monotone exponents)) floor

/-- The point's stored coordinate bound supplies the signed ordinate
guard for the literal strip Gamma observation. -/
theorem gamma_floor_at_vertex (S i j T h e p r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (right : Γ ⊢[PRAAx] le i (two*S))
    (top : Γ ⊢[PRAAx] le j (two*(S*T))) (parity : Γ ⊢[PRAAx] le e one)
    (height : Γ ⊢[PRAAx] le (factorHeight T) h)
    (hp : Γ ⊢[PRAAx] le (factorGammaClock T (stripOffset S i) (stripDenominator S) e
      (stripOrdinate (reportOrdinate S T j))) p)
    (hr : Γ ⊢[PRAAx] le (factorScaleClock T (stripOffset S i) (stripDenominator S) e
      (stripOrdinate (reportOrdinate S T j))) r) :
    Γ ⊢[PRAAx] lower (factorSample T (stripOffset S i) (stripDenominator S) e
      (stripOrdinate (reportOrdinate S T j)) p r) one (unit (gammaExponent h)) :=
  gamma_floor_at_query S i T h e p r (reportOrdinate S T j)
    hS right (report_ordinate_bound S T j top) parity height hp hr

#print axioms gamma_parameter_at_query
#print axioms gamma_floor_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportGammaChart
