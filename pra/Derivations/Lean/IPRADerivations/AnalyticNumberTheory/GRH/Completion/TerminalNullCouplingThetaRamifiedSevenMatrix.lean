import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSevenTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesTest

/-! # The matrix programs at seven

The projected correction and slope inputs use one fixed choice
of local data for every length, number of forms and matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open BertrandCertificate (prime_7)
open ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num num_le)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem ramified_seven_matrix (d S : PTm 1) (hd : le one d ∈ theory M x) :
    let Ω := theory M x
    let s := CurveBranch.ramified
    let p : PTm 1 := num 7
    let k := d+d
    let q := pw p k
    let j := primePowerInverse p k one
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (monicMul q D R S (L one) (L one))
    let X := MonicBasis.basis q D one
    let ρ := generatorPower q D R S I
    let a := ramifiedSepticCoefficient k D R S ρ
    let H := septicWeight q D R S ρ
    let h := coeffMul q D R S ρ H
    let w := correctionData p d D R S V a h (s.period p)
    parameterPacket q p D I R S (L u) V ∈ Ω ∧
    correctionOrder slopeProgram q D w ∈ Ω ∧
    projectedTable slopeProgram p I d w
      (s.reducedSeries p I zero zero d (scalarVector p I two H) (unit (monicPacket p I zero zero))) ∈ Ω ∧
    ∀ m N P : PTm 1,
      slopeInputs s Ω (matrixProgram q D R S d m P) (correctionProgram slopeProgram q D R S d m P w)
        p k D R S X d m N a h (var 0) (var 0) := by
  intro Ω s p k q j I D u R L V X ρ a H h w
  have ctx := prepend hd (by simp [Uses] : Uses Ω [])
  have results := ramified_seven_tests d S (item ctx 0)
  have hp : [le one d] ⊢[PRAAx] prime p := prime_7
  have hw : [le one d] ⊢[PRAAx] neg (dvd p (num 3)) :=
    .impI (not_dvd_num 3 7 (by decide) (by decide) (.eqRefl _) .hyp0)
  have wide : [le one d] ⊢[PRAAx] le (p+one) D := by
    have size : [le one d] ⊢[PRAAx] I ≐ num 6 :=
      (monus_succ p zero).eqTrans ((congrPred (monus_zero p)).eqTrans (pred_succ (num 6)))
    unfold D
    ipra_rw [size]
    unfold p
    ipra_le!
  have packet := close (maximal M x) ctx results.andE₁
  have prime7 := close (maximal M x) ctx hp
  have rest := results.andE₂.andE₂.andE₂
  have test : seriesTest s Ω p k D R S d (curveSeries p k D R S X d a h) :=
    ⟨num 3,close (maximal M x) ctx hw,close (maximal M x) ctx rest.andE₁⟩
  obtain ⟨low,rows⟩ := computed_slope p d D I R S (L u) V a h (s.period p)
    prime7 (close (maximal M x) ctx wide) packet (close (maximal M x) ctx rest.andE₂.andE₁)
  refine ⟨packet,low,close (maximal M x) ctx rest.andE₂.andE₂,fun m N P => ?_⟩
  exact slope_inputs_of_matrix s slopeProgram p D I R S X d m N a h P w (L u) V
    prime7 hd packet rows (matrix_twists_of_series s p D I R S X d m N a h P (L u) V prime7 hd packet test)

#print axioms ramified_seven_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
