import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLocalLog

/-! # The inert local logarithm from a normalized denominator

The two input rows are an initial coefficient and a horizontal
equation in the base ring. The translated ring is used internally. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Coefficients TableRing
open Cleared (inertSampleScalar mappedThetaAction)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)
open MonicCoefficients (translatedRelation translationEmbeddingData)

theorem inert_denominator_sample {M : PRAModel} {x : M.V} (p d δ a m P e : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (odd : (rem p two ≐ one) ∈ theory M x) (miss : noRoot p δ ∈ theory M x) :
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let b := inertSampleScalar p D a
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    (entry P zero ≐ coeffUnit q D R zero) ∈ theory M x →
    horizontalThetaFormula q D R zero (succ (succ d)) a
      (coeffScalar q D R zero (pred q * δ)) δ m P e ∈ theory M x →
    let j := primePowerInverse p k δ
    let r := translatedRelation q p D u δ
    let X := translationEmbeddingData q p D zero u δ
    let α := monicRoot p k D zero u δ
    let g := mappedThetaAction packedEvalBody q (two*D) r zero X d a α δ j m P e
    let h := TableRing.quadraticWeight q D p (coeffScale q D j (entry P one))
    let V := scalarVector q D (pred q) (actionScalar q D R zero b)
    let C := inertSymmetryCoefficient p d zero a u δ zero g
    localLog .inert (theory M x) p d δ u a h V C zero := by
  intro k q D b u R initial formula j r X α g h V C
  have result := ipra_fact [hp,hd,odd,miss,initial,formula] =>
    inert_twist_of_denominator p d zero a δ zero m P e hp hd odd miss initial formula
  exact ⟨result.1,result.2.2⟩

#print axioms inert_denominator_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
