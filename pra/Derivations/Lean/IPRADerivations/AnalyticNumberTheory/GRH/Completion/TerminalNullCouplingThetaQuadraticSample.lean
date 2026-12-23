import IPRADerivations.Algebra.DividedPowers.RamifiedSampleAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSample

/-! # The ramified logarithm from a quadratic test

The degree-p coefficient determines the scalar and the relation in
the larger ring. The correction is chosen from the resulting curve. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse primitiveSeed)
open Primes (prime)

theorem ramified_quadratic_sample {M : PRAModel} {x : M.V} (p d δ a₀ g₀ : PTm 1)
    (hp : prime p ∈ theory M x) (odd : (rem p two ≐ one) ∈ theory M x)
    (hd : le one d ∈ theory M x) (sym : quadraticActionTest p d zero a₀ g₀ ∈ theory M x) :
    let b := entry (entry g₀ p) zero
    let a := ramifiedParameter p d zero a₀ b
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R zero
    let V := scalarVector q D (pred q) (monicMul q D R zero (L b) (L b))
    let A := ramifiedQuarter p d D R zero a
    let h := monicMul q D R zero (generatorPower q D R zero I) A
    localLog .ramified (theory M x) p d δ u a h V A (primitiveSeed p) := by
  intro b a q j I D u R L V A h
  let Γ := [prime p, rem p two ≐ one, le one d, quadraticActionTest p d zero a₀ g₀]
  obtain ⟨f,test⟩ := ramified_sample_action (Γ := Γ) p d zero zero a₀ g₀
    Prf.hyp0 Prf.hyp1 Prf.hyp2 Prf.hyp3
  obtain ⟨hb,action⟩ := mem_and_iff.mp (of_derivation (ipra_uses [hp,odd,hd,sym]) test)
  exact ramified_sample p d δ a b f hp odd hd hb action

#print axioms ramified_quadratic_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
