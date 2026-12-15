import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeBaseTest

/-! # The corrected curve at three passes the full divisibility test

Use the computed inert twist and slope tests at the same precision.
The only remaining input for the positive-degree source is rational. -/

set_option autoImplicit false
set_option maxHeartbeats 4970000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_base_divisible (d S : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] indexDivisible (num 3) (inertDegree (num 3)) (succ d) (threeBaseTest d S) := by
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let R := weightedRoot q p (pred q * primePowerInverse p k two)
  let X := MonicBasis.basis q D one
  let c := (threeCoefficients d S zero).1
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hg : Γ ⊢[PRAAx] neg (dvd p two) :=
    .impI (not_dvd_num 2 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have data := inert_three_computed d S zero hd
  ipra_rcases data as ⟨maps,res,packet,_,twist,logData⟩
  have bounds := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have low : Γ ⊢[PRAAx] correctionOrder slopeProgram q D c := slope_program_order _ _ _ _ _ _ _ _
  have rows := slope_rows_of_tests _ _ _ _ _ _ _ _ _ _ _ hp (ExponentialScales.inert_width p hp)
    packet logData.andE₁
  exact inert_correction_index _ _ slopeProgram p D R S X d _ _ _ _ _ _ _ _ two _ c hp hd
    (le_trans Common.one_le_two bounds.andE₁) bounds.andE₂.andE₁ maps hg res low rows twist

open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_rational_grid (v : FamilyNetwork 1) (b d A j : PTm 1) (G : PTm 2)
    (hd : le one d ∈ theory M x) :
    let p : PTm 1 := num 3
    let r : PTm 1 := num 5*(one*one)
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ theory M x
    let raw := fun e => wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e d
    coefficients p A (Algebra.FiniteSeries.wordBlock d L) ∈ theory M x →
    (∀ e, word e → ((d ≐ num 4*j ⋏ inst2 G e (var 0) ≐ unitWeight (raw e) (pw (num 28) j)) ⋎
      (raw e ≐ scalarZero ⋏ inst2 G e (var 0) ≐ scalarZero)) ∈ theory M x) →
    threeSource v (theory M x) b d G := by
  intro p r z L word raw ha value
  have ctx := prepend hd (by simp [Uses] : Uses (theory M x) [])
  have div := close (maximal M x) ctx (three_base_divisible d zero (item ctx 0))
  exact three_source_of_base_test v b d zero A j G hd div ha value

#print axioms three_base_divisible
#print axioms three_source_of_rational_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
