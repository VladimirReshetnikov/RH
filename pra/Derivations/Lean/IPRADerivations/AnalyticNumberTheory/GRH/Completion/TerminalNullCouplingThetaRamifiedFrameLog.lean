import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrameLog
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedCurveLog

/-! # The ramified logarithm at the Fourier width

The signed action uses the sum I + I, while the stage uses I times two.
Transport the three comparisons at that width. The logarithm supplies
twice the coefficient A in the projected table. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open HeckeColengthResidueSums (scalarVector)
open MonicCoefficients (packet_scalar_unit)
open Primes (prime)

variable {M : PRAModel} {x : M.V}

theorem frame_curve_of_ramified_log (v : FamilyNetwork 1) (gen : Generated M x)
    (d c u a h V A w : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x) (hc : le two c ∈ theory M x)
    (odd : (rem v.p two ≐ one) ∈ theory M x) (hw : neg (dvd v.p w) ∈ theory M x) :
    let p := v.p
    let I := monus p one
    let J := I+I
    let q := pw p (d+d)
    let R := weightedRoot q p u
    parameterPacket q p J I R zero (actionScalar q J R zero u) V ∈ theory M x →
    integralTwist p (d+d) J R zero d one (primeLift p (d+d) J R zero w) (inverseWeight p w)
      (curveSeries p (d+d) J R zero (MonicBasis.basis q J one) d a h) ∈ theory M x →
    ramifiedLogResult p d J I R zero V a h A ∈ theory M x →
    neg (dvd p u) ∈ theory M x ∧
      logFrame .ramified v (theory M x) d c u a h V (scalarVector p I two A) := by
  intro p I J q R packet twist log
  let D := CurveBranch.ramified.denominator p
  have width : (D ≐ J) ∈ theory M x := by
    change (I*two ≐ I+I) ∈ theory M x
    ipra_derive []
    ipra_ring
  have hu := ipra_fact [packet] => packet_scalar_unit q p J I R zero u V packet
  refine ⟨hu,frame_curve_of_log .ramified v gen d c u a h (actionScalar q D R zero u) V
    (scalarVector p I two A) hp odd hd hc ?_ ?_ ⟨w,hw,?_⟩⟩
  · change parameterPacket q p D I R zero (actionScalar q D R zero u) V ∈ theory M x
    ipra_derive [width,packet]
    ipra_rw [width] using [subst_parameterPacket,subst_actionScalar]
    exact packet
  · change ramifiedLogResult p d D I R zero V a h A ∈ theory M x
    ipra_derive [width,log]
    ipra_rw [width] using [subst_ramifiedLogResult]
    exact log
  · change integralTwist p (d+d) D R zero d one (primeLift p (d+d) D R zero w) (inverseWeight p w)
      (curveSeries p (d+d) D R zero (MonicBasis.basis q D one) d a h) ∈ theory M x
    ipra_derive [width,twist]
    ipra_rw [width] using [subst_integralTwist,subst_primeLift,subst_curveSeries,MonicBasis.subst_basis]
    exact twist

#print axioms frame_curve_of_ramified_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
