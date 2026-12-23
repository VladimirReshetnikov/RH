import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrameParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket

/-! # A computed correction for a Fourier frame

Use the functional equations in the weighted parameter packet
to compute the correction program and its complete residue table.
The inverse scalar is taken at the same precision as the twist. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem CurveBranch.base_packet (s : CurveBranch) (p d u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (guard : Γ ⊢[PRAAx] s.guard p)
    (hd : Γ ⊢[PRAAx] le one d) (hu : Γ ⊢[PRAAx] neg (dvd p u)) :
    let D := s.denominator p
    let q := pw p (d+d)
    let R := weightedRoot q p u
    let L := actionScalar q D R zero
    Γ ⊢[PRAAx] parameterPacket q p D (s.rate p) R zero (L u) (L (primePowerInverse p (d+d) u)) := by
  intro D q R L
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hi := (s.parameter_bounds p hp guard).andE₁
  have cut := (s.scale_laws p hp).andE₁
  have hD := le_trans hi cut
  have pos := le_trans Common.one_le_two hD
  refine weighted_packet q p D (s.rate p) zero u _ hp.andE₁ hq (Common.dvd_pw p hk)
    (le_trans Common.one_le_two hi) cut hD ?_
  exact scalar_unit_inverse q D R zero u _ hq pos
    (weighted_root_lt q p D u (le_trans Common.one_le_two hq) pos)
    ((rem_of_eq (mul_comm _ _)).eqTrans (prime_power_inverse p (d+d) u hp hk hu))

variable {M : PRAModel} {x : M.V}

theorem frame_curve_of_functional (s : CurveBranch) (v : FamilyNetwork 1) (gen : Generated M x)
    (d c u a h P C Y W T : PTm 1)
    (hp : prime v.p ∈ theory M x) (guard : s.guard v.p ∈ theory M x)
    (hd : le one d ∈ theory M x) (hc : le two c ∈ theory M x)
    (hu : neg (dvd v.p u) ∈ theory M x) :
    let p := v.p
    let D := s.denominator p
    let I := s.rate p
    let q := pw p (d+d)
    let R := weightedRoot q p u
    let V := actionScalar q D R zero (primePowerInverse p (d+d) u)
    let w := correctionData p d D R zero V a h (s.period p)
    let y := frameParameterData v d D c u
    let z := frameResidueData v D I c
    functionalData s p d D I R zero P a h C Y W T ∈ theory M x →
    parameterTest s v (theory M x) d D c u a h →
    frameCurve s v (theory M x) (composeBody slopeProgram packedEvalBody) d D I c u
      (inst2 packedEvalBody (scalarVector p I one C) z)
      (inst2 packedEvalBody (unit (monicPacket p I zero zero)) z)
      (inst2 packedEvalBody a y) (inst2 packedEvalBody h y) (pairT w y) := by
  intro p D I q R V w y z data test
  let U := actionScalar q D R zero u
  have packet : parameterPacket q p D I R zero U V ∈ theory M x :=
    ipra_fact [hp,guard,hd,hu] => s.base_packet p d u hp guard hd hu
  have wide := (mem_and_iff.mp (ipra_fact [hp,guard] => s.parameter_bounds p hp guard)).2
  have res := ipra_fact [hp,wide,packet,guard,data] =>
    functional_data s p d D I R zero U V P a h C Y W T hp wide packet guard data
  obtain ⟨tests,table⟩ := mem_and_iff.mp res
  obtain ⟨low,rows⟩ := computed_slope p d D I R zero U V a h (s.period p) hp wide packet tests
  exact frame_curve_of_parameter s v gen slopeProgram d c u a h _ _ w hp guard hd hc low rows table test

#print axioms CurveBranch.base_packet
#print axioms frame_curve_of_functional

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
