import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedFrameLog

/-! # Local logarithms in the two prime branches

The parameter ring depends on the prime, before passage to the
conductor extension. Only the inert branch tests a quadratic twist.
The ramified branch reads its scalar correction with weight two. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (translatedCurveTwist)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open HeckeColengthResidueSums (scalarVector)
open Primes (prime)

def localCoefficient (s : CurveBranch) (p C : PTm 1) :=
  scalarVector p (s.rate p) (match s with | .ramified => two | .inert => one) C

def localLog (s : CurveBranch) (Ω : Set (Fm PTm 1)) (p d δ u a h V C w : PTm 1) : Prop :=
  let q := pw p (d+d)
  let R := weightedRoot q p u
  let I := s.rate p
  let D := match s with | .inert => I | .ramified => I+I
  parameterPacket q p D I R zero (actionScalar q D R zero u) V ∈ Ω ∧
    match s with
    | .inert =>
      translatedCurveTwist p (d+d) D zero u δ w d a h ∈ Ω ∧
      inertLogResult p d R zero V a h C ∈ Ω
    | .ramified =>
      neg (dvd p w) ∈ Ω ∧
      integralTwist p (d+d) D R zero d one (primeLift p (d+d) D R zero w) (inverseWeight p w)
        (curveSeries p (d+d) D R zero (MonicBasis.basis q D one) d a h) ∈ Ω ∧
      ramifiedLogResult p d D I R zero V a h C ∈ Ω

theorem log_frame_of_local {M : PRAModel} {x : M.V} (s : CurveBranch) (v : FamilyNetwork 1)
    (gen : Generated M x) (d c δ u a h V C w : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hc : le two c ∈ theory M x) (odd : (rem v.p two ≐ one) ∈ theory M x)
    (even : dvd two c ∈ theory M x) (miss : s = .inert → noRoot v.p δ ∈ theory M x)
    (test : localLog s (theory M x) v.p d δ u a h V C w) :
    neg (dvd v.p u) ∈ theory M x ∧
      logFrame s v (theory M x) d c u a h V (localCoefficient s v.p C) := by
  cases s with
  | inert =>
    obtain ⟨packet,twist,log⟩ := test
    exact frame_curve_of_inert_log v gen d c u a h V C δ w hp hd hc odd even (miss rfl)
      packet twist log
  | ramified =>
    obtain ⟨packet,hw,twist,log⟩ := test
    exact frame_curve_of_ramified_log v gen d c u a h V C w hp hd hc odd hw packet twist log

#print axioms log_frame_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
