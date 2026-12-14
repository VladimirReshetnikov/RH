import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeComputed

/-! # The two inputs for the correction at three

The first term contains the data for the slope program. The second
is the leading scalar of the inert series in residue width eight. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num)
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open Coefficients
open TableRing OrdinaryRing
open RationalMap
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeCoefficients (d S s : PTm n) : PTm n × PTm n :=
  let branch := CurveBranch.inert
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let u := pred q * primePowerInverse p k two
  let R := weightedRoot q p u
  let L := actionScalar q D R S
  let V := scalarVector q D (pred q) (L two)
  let X := MonicBasis.basis q D one
  let j := primePowerInverse p k (num 32)
  let a := septicThreeCoefficient q D R S X j k
  let K := septicThreeRadical q D R S j k
  let h := septicThreeWeight q D R S K k
  let J := two*D
  let r := shiftedRelation q p D u
  let Y := shiftedParameter q p D s u
  let γ := MonicBasis.basis q J one
  let x := shiftedData q p D s u
  let y := evenShiftData q D R S
  let i := imaginaryLift q J r s γ Y j (num 8*k)
  let M := inst2 monicEvalBody K x
  let α := septicAlpha q J r s i M
  let A := septicTableA q J r s M
  let B := septicTableB q J r s M
  let C := septicTableC q J r s i M
  let g := polynomialMapAction q J r s d (inst2 monicEvalBody a x) (num 11) A B C
  let E := inertCoordinate monicEvalBody evenRetraction p k D D d a J r s x y one one α g
  let w := correctionData p d D R S V a h (branch.period p)
  let c := inertLogCoefficient p d R S (L u) a E
  (w, scalarVector p D one c)

theorem three_coefficients (d S s : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 3
    let q := pw p (d+d)
    let D := inertDegree p
    let u := pred q * primePowerInverse p (d+d) two
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L two)
    let a := threeCoefficients d S s
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏
      projectedTable slopeProgram p D d a.1
        (inertSeries p D zero zero d a.2 (unit (monicPacket p D zero zero))) := by
  intro p q D u R L V a
  have tests := (inert_three_computed d S s hd).andE₂.andE₂
  exact .andI tests.andE₁ tests.andE₂.andE₂.andE₂.andE₂

#print axioms three_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
