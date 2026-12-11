import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReciprocalSeriesBudget
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInversePowerEnvelope
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.Powers.GaussianEulerRealPowerLowerOrder

/-!
# Positive majorant for the finite twist reciprocal prefix

The literal Dirichlet rows at the original clock have a positive
real-axis majorant obtained by adding two units of sample precision.
Its prefix retains the original inverse-gap bound and adds only the
number of sampled rows times that correction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (im oneCode)
open GaussianEulerPositiveScalingConstant (inverseF inverseData shifted_coefficient)
open GaussianGammaZetaMellinDampedImproper (parameters dirichletBody dirichlet_at)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianGammaEulerHeadLower (translated)
open GaussianNamedFiniteSumFamily (body term_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalAxisMajorant (dominates dominates_congr)
open GaussianRationalAxisEnvelope (envelopeRows envelope_row_at envelope_sum_bound)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (axis axis_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Source" => GaussianEulerIntegralGammaIdentification.source

def reciprocalRows : PTm 2 := body inverseF dirichletBody
def reciprocalData (p z R B A : PTm n) : PTm n :=
  pairT p (parameters (shifted z B) (R+one) B A)
def majorantData (p z R B A : PTm n) : PTm n := pairT (reciprocalData p z R B A) (unit p)
ipra_subst reciprocalData
ipra_subst majorantData

abbrev majorantRows : PTm 2 := envelopeRows reciprocalRows

private theorem shifted_real (z B : PTm n) (hz : Γ ⊢[PRAAx] ZT.eq (im z) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (im (shifted z B)) (ZT.ofNat zero) := by
  apply ZT.derive
  simp only [shifted, translated, GaussianRootAlgebra.im_add, GaussianRootAlgebra.im_scale,
    GaussianRootAlgebra.im_one, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  rw [ZT.toZ_eq hz, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

private theorem shifted_axis (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] ZT.eq (im z) (ZT.ofNat zero)) : Γ ⊢[PRAAx] axis (ofGaussian (shifted z B) B) :=
  axis_congr (shifted_coefficient (shifted z B) B hB)
    (GaussianEulerRealPowerLowerOrder.coefficient_axis _ B hB
      (shifted_real (shifted z B) B (shifted_real z B hz)))

theorem row_at (p z R B A i : PTm n) :
    Γ ⊢[PRAAx] inst2 reciprocalRows i (reciprocalData p z R B A) ≐
      ap2 inverseF p (inverseData (shifted z B) B (succ i) one) :=
  (term_at inverseF dirichletBody i p (parameters (shifted z B) (R+one) B A)).eqTrans
    (congrAp2 inverseF (.eqRefl p) (dirichlet_at _ _ _ _ _))

theorem row_dominated (p z R B A i : PTm n) (hs : Γ ⊢[PRAAx] Source z R B A)
    (hz : Γ ⊢[PRAAx] ZT.eq (im z) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] dominates (inst2 reciprocalRows i (reciprocalData p z R B A))
      (inst2 majorantRows i (majorantData p z R B A)) := by
  let W := shifted z B
  let x := reciprocalData p z R B A
  let H := unit p
  let q := ap2 inverseF p (inverseData W B (succ i) one)
  have hB := hs.andE₁.andE₂.andE₁.andE₁
  have read := row_at (Γ := Γ) p z R B A i
  have majorant : Γ ⊢[PRAAx] inst2 majorantRows i (majorantData p z R B A) ≐
      GaussianRationalAxisEnvelope.envelope q H := by
    apply (envelope_row_at reciprocalRows i x H).eqTrans
    ipra_congr (GaussianRationalAxisEnvelope.envelope (var 0) (var 1) : PTm 2)
      with [read, .eqRefl H] using [GaussianRationalAxisEnvelope.subst_envelope]
  exact dominates_congr read.eqSymm majorant.eqSymm (GaussianEulerInversePowerEnvelope.inverse_dominated
    p W B (succ i) one (.andI hB (.andI (Common.one_le_succ _) (le_refl one))) (shifted_axis z B hB hz))

theorem positive_majorant_rows (p M z R B A : PTm n) (hs : Γ ⊢[PRAAx] Source z R B A)
    (hz : Γ ⊢[PRAAx] ZT.eq (im z) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] positiveTerms majorantRows M (majorantData p z R B A) := by
  ipra_enter [_hi] with [hs, hz] using [subst_majorantData, GaussianEulerIntegralGammaIdentification.subst_source,
    ComplexLogarithmRemainder.subst_im, ZT.subst_eq, ZT.subst_ofNat]
  have row := row_dominated (Syn.shift p) (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift A) (var 0) hs hz
  exact .andI row.andE₁ row.andE₂.andE₁

theorem majorant_prefix_budget (p M z R B A : PTm n) (hs : Γ ⊢[PRAAx] Source z R B A)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] bounded (sum majorantRows M (majorantData p z R B A))
      ((one+two*A)*unit p+num 5*M) (unit p) := by
  have raw := TwistReciprocalSeriesBudget.reciprocal_prefix_budget p M z R B A hs hM
  have h := envelope_sum_bound reciprocalRows M (reciprocalData p z R B A) _ (unit p)
    (unit_positive p) raw
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) h

#print axioms row_dominated
#print axioms majorant_prefix_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalEnvelope
