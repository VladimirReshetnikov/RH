import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeComputed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertMatrixTests

/-! # Projected correction and arbitrary matrix programs at three

The degree-sixteen extension, speed and correction are fixed
before choosing the number of forms or the matrix program. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num not_dvd_num)
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open Coefficients
open TableRing OrdinaryRing
open RationalMap
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {G : PRAModel} {t : G.V}

theorem inert_three_matrix (d S s : PTm 1) (hd : le one d ∈ theory G t) :
    let Ω := theory G t
    let branch := CurveBranch.inert
    let p : PTm 1 := num 3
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
    parameterPacket q p D D R S (L u) V ∈ Ω ∧
    correctionOrder slopeProgram q D w ∈ Ω ∧
    projectedTable slopeProgram p D d w
      (branch.reducedSeries p D zero zero d (scalarVector p D one c) (unit (monicPacket p D zero zero))) ∈ Ω ∧
    ∀ m N P : PTm 1,
      slopeInputs branch Ω (matrixProgram q D R S d m P) (correctionProgram slopeProgram q D R S d m P w)
        p k D R S X d m N a h (var 0) (var 0) := by
  intro Ω branch p k q D u R L V X j a K h J r Y γ x y i M α A B C g E w c
  let Z := linearSpeed q J r s one one α
  have ctx := prepend hd (by simp [Uses] : Uses Ω [])
  have hp : [le one d] ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hc : [le one d] ⊢[PRAAx] neg (dvd p two) :=
    .impI (not_dvd_num 2 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have wide : [le one d] ⊢[PRAAx] le (p+one) D :=
    le_congr (succ_eq_add_one (num 3)) inert_three_degree.eqSymm
      (num_le (a := 4) (b := 8) (by decide))
  have data := inert_three_computed d S s (item ctx 0)
  have tests := data.andE₂.andE₂
  have last := tests.andE₂.andE₂
  obtain ⟨packet,_,_,twists⟩ := inert_matrix_tests monicEvalBody evenRetraction
    p d D D R S (L u) V a h J r s x y Z two (septicNormError q J r s α)
    ctx hp (item ctx 0) hc data.andE₁ data.andE₂.andE₁
    (.andI tests.andE₁ (.andI tests.andE₂.andE₁ last.andE₁))
  have prime3 := close (maximal G t) ctx hp
  obtain ⟨low,rows⟩ := computed_slope p d D D R S (L u) V a h (branch.period p)
    prime3 (close (maximal G t) ctx wide) packet (close (maximal G t) ctx last.andE₂.andE₁)
  refine ⟨packet,low,close (maximal G t) ctx last.andE₂.andE₂,fun m N P => ?_⟩
  exact slope_inputs_of_matrix branch slopeProgram p D D R S X d m N a h P w (L u) V
    prime3 hd packet rows (twists m N P)

#print axioms inert_three_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
