import IPRADerivations.Algebra.FiniteSeries.MonicScalarInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertFrameParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertLogData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComputedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket

/-! # The Fourier correction directly from a logarithm

The logarithm already supplies the slope divisibilities and the full
projected correction. Use the inverse vector V from that calculation
when computing the correction in the base packet. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (translatedCurveTwist)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open HeckeColengthResidueSums (scalarVector)
open MonicCoefficients (packet_scalar_unit)
open Primes (prime)

variable {M : PRAModel} {x : M.V}

/-- C is the projected logarithm coefficient, including its branch weight. -/
abbrev logFrame (s : CurveBranch) (v : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (d c u a h V C : PTm 1) : Prop :=
  let p := v.p
  let D := s.denominator p
  let I := s.rate p
  let R := weightedRoot (pw p (d+d)) p u
  let w := correctionData p d D R zero V a h (s.period p)
  let y := frameParameterData v d D c u
  let z := frameResidueData v D I c
  frameCurve s v Ω (composeBody slopeProgram packedEvalBody) d D I c u
    (inst2 packedEvalBody C z) (inst2 packedEvalBody (unit (monicPacket p I zero zero)) z)
    (inst2 packedEvalBody a y) (inst2 packedEvalBody h y) (pairT w y)

theorem frame_curve_of_log (s : CurveBranch) (v : FamilyNetwork 1) (gen : Generated M x)
    (d c u a h U V C : PTm 1)
    (hp : prime v.p ∈ theory M x) (guard : s.guard v.p ∈ theory M x)
    (hd : le one d ∈ theory M x) (hc : le two c ∈ theory M x) :
    let p := v.p
    let D := s.denominator p
    let I := s.rate p
    let q := pw p (d+d)
    let R := weightedRoot q p u
    let w := correctionData p d D R zero V a h (s.period p)
    parameterPacket q p D I R zero U V ∈ theory M x →
    (slopeTests p d D R zero a h (s.period p) ⋏ projectedTable slopeProgram p I d w
      (s.reducedSeries p I zero zero d C (unit (monicPacket p I zero zero)))) ∈ theory M x →
    parameterTest s v (theory M x) d D c u a h →
    logFrame s v (theory M x) d c u a h V C := by
  intro p D I q R w packet log test
  have wide := (mem_and_iff.mp (ipra_fact [hp,guard] => s.parameter_bounds p hp guard)).2
  obtain ⟨div,table⟩ := mem_and_iff.mp log
  obtain ⟨low,rows⟩ := computed_slope p d D I R zero U V a h (s.period p) hp wide packet div
  exact frame_curve_of_parameter s v gen slopeProgram d c u a h C _ w hp guard hd hc low rows table test

theorem frame_curve_of_inert_log (v : FamilyNetwork 1) (gen : Generated M x)
    (d c u a h V L δ t : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x) (hc : le two c ∈ theory M x)
    (odd : (rem v.p two ≐ one) ∈ theory M x) (even : dvd two c ∈ theory M x)
    (miss : noRoot v.p δ ∈ theory M x) :
    let p := v.p
    let D := CurveBranch.inert.denominator p
    let q := pw p (d+d)
    let R := weightedRoot q p u
    parameterPacket q p D D R zero (actionScalar q D R zero u) V ∈ theory M x →
    translatedCurveTwist p (d+d) D zero u δ t d a h ∈ theory M x →
    inertLogResult p d R zero V a h L ∈ theory M x →
    neg (dvd p u) ∈ theory M x ∧ logFrame .inert v (theory M x) d c u a h V (scalarVector p D one L) := by
  intro p D q R packet twist log
  have hu := ipra_fact [packet] => packet_scalar_unit q p D D R zero u V packet
  have test := inert_parameter_test v d c u a h δ t hp hd hc hu odd even miss twist
  exact ⟨hu,frame_curve_of_log .inert v gen d c u a h (actionScalar q D R zero u) V _
    hp hp.1 hd hc packet log test⟩

#print axioms frame_curve_of_log
#print axioms frame_curve_of_inert_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
