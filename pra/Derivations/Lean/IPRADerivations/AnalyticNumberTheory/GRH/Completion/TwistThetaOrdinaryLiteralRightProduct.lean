import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightScheduledProduct

/-! The finite right-edge product for the ordinary Legendre twist,
with the exact principal and Möbius coefficient bodies. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLiteralRightProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_same)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaNativeReciprocalSchedule (tailScale coefficient_clock_paid)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaOrdinaryDirichletInverse (ordinary_prefix_caps ordinary_rectangle_at_scale)
open TwistThetaRightCommonBudget (compactDen)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightDirichletPrefix (amplitudeCap)
open TwistThetaRightGridFactor (native_grid_factor)
open TwistThetaRightGridSchedule (meshDemand commonClock reciprocal_clock_paid native_mesh_guard scheduled_grid_payment)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightProductAssembly (right_grid_product productError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem grid_amplitude (f : PTm 2) (C : PTm n) (unitRows : Γ ⊢[PRAAx] unitAmplitudes f C zero) :
    Γ ⊢[PRAAx] amplitudeCap f C zero two := by
  unfold amplitudeCap
  unfold unitAmplitudes at unitRows
  ipra_enter [hi] with [unitRows]
  ipra_scope i _ _
  ipra_specialize unitRows at i as cap with [hi] using [subst_inst2, Syn.subst_subst, Syn.up_succ]
  exact bounded_radius_mono_same (le_refl one) (le_succ_self one) cap

/-- The scheduled literal ordinary grids give the right product estimate
using the principal sequence before applying the odd Legendre twist. -/
theorem literal_scheduled_product (H C W E T d z r w B R G M P U : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (mesh : Γ ⊢[PRAAx] le (meshDemand C P R E T z) W)
    (clock : Γ ⊢[PRAAx] le (commonClock C P R E T (E*fineStart C W)) r)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (hC : Γ ⊢[PRAAx] le (tailScale P*tailScale P) C)
    (gamma : Γ ⊢[PRAAx] distanceBounded
      (compactQuadrature C W E T (E*fineStart C W) one r z r w B) G one P)
    (cap : Γ ⊢[PRAAx] bounded G M one)
    (productPay : Γ ⊢[PRAAx] le (productError (num 8) M*U) (num 9*P)) :
    let V := E*fineStart C W
    let y := gridData r w B V
    Γ ⊢[PRAAx] distanceBounded
      (qmul (originGrid plainBody gridPhase H C d V one r zero z y)
        (originGrid mobiusBody gridPhase H C d V one r zero z y)) (qmul G G) (num 9) U := by
  intro V y
  let D := compactDen V r r r r
  let F := T*(E*E)
  have factPositive := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [factPositive, hW, hE] using [V, fineStart]
  have cells := positive_product _ _ (GaussianNamedInverseRate.denominator_positive V r r hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive r r (V*V) (by ipra_pos with [hV]))
  have hDen : Γ ⊢[PRAAx] le one (F*D) := by
    ipra_pos with [hT, hE, hV, cells, unit_positive (Γ := Γ) r] using [F, D, compactDen]
  have hCount : Γ ⊢[PRAAx] le one C := le_trans (by ipra_pos with [hP] using [tailScale]) hC
  have hB := hs.andE₁
  have clock' := reciprocal_clock_paid C P R E T V r clock
  have caps := ordinary_prefix_caps d C r w B hB hw hCount (coefficient_clock_paid C P r clock')
  have inverse := ordinary_rectangle_at_scale d C P r w B hd odd hB hw hP hC clock'
  have pay := scheduled_grid_payment C P R E T W r z (le_trans (le_succ_self one) hE) head tail mesh clock
  have kernel := native_mesh_guard C P R E T W z mesh
  have left := native_grid_factor plainBody H C W E T d one r r zero z r r w B R two
    hW hE hT hH hs (le_refl one) hw kernel (grid_amplitude plainBody C (plain_unit_amplitudes C zero))
  have right := native_grid_factor mobiusBody H C W E T d one r r zero z r r w B R two
    hW hE hT hH hs (le_refl one) hw kernel (grid_amplitude mobiusBody C (mobius_unit_amplitudes C zero))
  have paid := le_congr (.eqRefl _) (one_mul _).eqSymm pay
  have leftNear := distance_radius_mono _ _ _ _ one P hDen hP paid left
  have rightNear := distance_radius_mono _ _ _ _ one P hDen hP paid right
  exact distance_radius_mono _ _ _ _ _ _ hP hU productPay
    (right_grid_product _ _ _ _ _ _ _ _ _ hP caps.andE₁ caps.andE₂ cap leftNear rightNear gamma inverse)

#print axioms literal_scheduled_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLiteralRightProduct
