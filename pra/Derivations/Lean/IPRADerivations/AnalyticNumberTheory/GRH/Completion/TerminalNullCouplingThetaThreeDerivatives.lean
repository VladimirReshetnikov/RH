import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeComparison
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalQuadraticFactorial

/-! # Compare the four-site jet before its final normalization

Use a table B of residues of the cleared global derivatives. A
degree d coefficient may have the denominator 3^floor(d/2) d!.
Agreement with B implies the required integrality even at d = 0.
The positive-degree test compares the unnormalized coefficient
with a multiple of X^d computed from B. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open LeanProofs.IPRA.PTm (num)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (inertDegree)
open MinorSubst (volume degreeWord)
open ModularArithmetic (primePowerInverse)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalQuadraticFactorial (quadraticFactorial quadratic_bound quadratic_clear)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem three_integral (d y r : PTm n)
    (h : Γ ⊢[PRAAx] agreesAt (num 3) (d+d)
      (multiply (natCode (quadraticFactorial (num 3) d)) y) (natCode r)) :
    Γ ⊢[PRAAx] integral (num 3) (multiply (natCode (quadraticFactorial (num 3) d)) y) := by
  have hp : Γ ⊢[PRAAx] prime (num 3) := prime_num 3 1 (by decide) (by decide) (by decide)
  exact integral_of_scalar_agreement hp (multiply_guard _ _) (VectorJet.nat_integral _ _ hp) h

variable {M : PRAModel} {x : M.V}

theorem three_source_of_derivatives (a : FamilyNetwork 1) (b d : PTm 1) (G B : PTm 2) :
    let z := threeNetwork a
    let p : PTm 1 := num 3
    let q := pw p (d+d)
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p (d+d) two)
    let N := volume z.Q b z.m
    let word := fun j => degreeWord d N j d ∈ theory M x
    let F := quadraticFactorial p d
    (∀ j : PTm 1, word j → agreesAt p (d+d) (multiply (natCode F) (inst2 G j (var 0)))
      (natCode (inst2 B j (var 0))) ∈ theory M x) →
    (le one d ∈ theory M x → ∃ S W : PTm 1,
      let A := sourceJet z b d D R S W (threeExponent a b d S)
      ∀ j : PTm 1, word j → (entry A (FiniteSeries.wordIndex d N j d) ≐
        derivativeVector p D d R S F (inst2 B j (var 0))) ∈ theory M x) →
    threeSource a (theory M x) b d G := by
  intro z p q D R N word F residues data
  have nil : Uses (theory M x) [] := by simp [Uses]
  have hp : ([] : List (Fm PTm 1)) ⊢[PRAAx] prime p :=
    prime_num 3 1 (by decide) (by decide) (by decide)
  constructor
  · intro j w
    have ctx := prepend (residues j w) nil
    exact close (maximal M x) ctx (quadratic_clear p d _ _ hp.wk (le_refl _)
      (le_add_right d d) (three_integral d _ _ Prf.hyp0))
  intro hd
  obtain ⟨S,W,read⟩ := data hd
  refine ⟨S,W,?_⟩
  intro V A H j w
  have ctx := prepend hd (prepend (residues j w) (prepend (read j w) nil))
  have packet := (three_coefficients d S zero (item ctx 0)).andE₁
  have hi := three_integral d _ _ (item ctx 1)
  refine close (maximal M x) ctx ((mul_pair_congr q D R S (.eqRefl _) (item ctx 2)).eqTrans ?_)
  exact derivative_target p D D d R S _ _ F _ _ hp.wk.wk.wk (item ctx 0) packet
    (RationalQuadraticFactorial.positive p d hp.wk.wk.wk) (quadratic_bound p d hp.wk.wk.wk (le_refl _))
    hi (item ctx 1)

#print axioms three_source_of_derivatives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
