import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightScheduledGridCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGridSchedule

/-! The paid original right grid at the first coefficient gives the
uniform norm cap needed for the product comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightScheduledGammaCap

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open TwistThetaCommonChartMesh (rightMesh right_mesh_paid)
open TwistThetaRightCommonBudget (compactDen compactError native_uniform_column)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGammaCap (cap_from_unit_column)
open TwistThetaRightGridSchedule (meshDemand commonClock native_mesh_guard scheduled_grid_payment)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightScheduledGridCap (grid_columns)
open TwistThetaRightTimeKernel (quadrature subst_kernelData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The Gamma target has a fixed bound independent of the common
precision or the mesh size. -/
theorem scheduled_gamma_cap (H C E T t K D N j z r w B R P G : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (ht : Γ ⊢[PRAAx] le one t) (hK : Γ ⊢[PRAAx] le one K) (hN : Γ ⊢[PRAAx] le one N)
    (hB : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] le j one)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hP : Γ ⊢[PRAAx] le two P)
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T) :
    let W := rightMesh t K D N
    let V := E*fineStart C W
    (Γ ⊢[PRAAx] le (T*V) H) →
    (Γ ⊢[PRAAx] le (meshDemand C P R E T z) W) →
    (Γ ⊢[PRAAx] le (commonClock C P R E T V) r) →
    (Γ ⊢[PRAAx] distanceBounded (compactQuadrature C W E T V j r z r w B) G one P) →
    (Γ ⊢[PRAAx] bounded G (num 3) one) := by
  intro W V hH mesh clock gamma
  let D₀ := compactDen V r r r r
  let F := T*(E*E)
  let A := (E*E+T)*D₀+compactError C E T V R r r r r z*F
  have hW := (right_mesh_paid t K D N ht hK hN).andE₂
  have hE₁ : Γ ⊢[PRAAx] le one E := le_trans (le_succ_self one) hE
  have factPositive := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE, hW, factPositive] using [V, fineStart]
  have hHV : Γ ⊢[PRAAx] le V H :=
    le_trans (le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hT)) hH
  have atZero : Γ ⊢[PRAAx] lt zero C := by ipra_le! with [hC]
  have columns := grid_columns H C E t K D N j r z r w B hE₁ ht hK hN hB hj hw hHV
  ipra_specialize columns at zero as cap with [atZero]
    using [quadrature, subst_kernelData, subst_sum, TwistThetaRightPhase.subst_gridData]
  have norm : Γ ⊢[PRAAx] bounded (quadrature gridPhase H zero V j r z (gridData r w B V)) (num 7) (num 4) :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) cap
  have grid := native_uniform_column C W E T H zero j r r z r r w B R
    atZero hW hE hT hH hs hj hw (native_mesh_guard C P R E T W z mesh)
  have hCell := positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r r hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive r r (V*V) (by ipra_pos with [hV]))
  have hDen : Γ ⊢[PRAAx] le one (F*D₀) := by
    ipra_pos with [hT, hE, hV, hCell, unit_positive (Γ := Γ) r] using [F, D₀, compactDen]
  have paid : Γ ⊢[PRAAx] le ((C*(two*A))*P) (F*D₀) :=
    scheduled_grid_payment C P R E T W r z hE₁ head tail mesh clock
  have hCount : Γ ⊢[PRAAx] le one (C*two) := by ipra_pos with [hC]
  have smaller : Γ ⊢[PRAAx] le (A*P) (F*D₀) :=
    le_trans (le_congr (one_mul (A*P)) (by ipra_ring) (mul_le_mul_right (A*P) hCount)) paid
  exact cap_from_unit_column _ G C W E T V j r z w B A (F*D₀) P hDen hP smaller norm grid gamma

#print axioms scheduled_gamma_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightScheduledGammaCap
