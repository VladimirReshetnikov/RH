import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeComparison
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation

/-! # The four-site test for a signed Taylor series with a quadratic correction

The rational table and parameter programs T and K are fixed for the
whole comparison. The source identity is a characteristic-zero
condition on G. The second test only uses the finite weighted sum.
No integrality or normalized vector equality is assumed separately. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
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
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem three_source_of_taylor (a : FamilyNetwork 1) (b d : PTm 1) (G T K : PTm 2) :
    let z := threeNetwork a
    let p : PTm 1 := num 3
    let q := pw p (d+d)
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p (d+d) two)
    let N := volume z.Q b z.m
    let word := fun j => degreeWord d N j d ∈ theory M x
    (∀ j : PTm 1, word j → (inst2 G j (var 0) ≐
      RationalQuadraticExponential.coefficient p d (inst2 T j (var 0)) (inst2 K j (var 0))) ∈ theory M x) →
    (le one d ∈ theory M x → ∃ S W : PTm 1,
      let A := sourceJet z b d D R S W (threeExponent a b d S)
      ∀ j : PTm 1, word j → (entry A (FiniteSeries.wordIndex d N j d) ≐
        taylorVector p D d R S (inst2 T j (var 0)) (inst2 K j (var 0))) ∈ theory M x) →
    threeSource a (theory M x) b d G := by
  intro z p q D R N word source data
  have nil : Uses (theory M x) [] := by simp [Uses]
  have hp : ([] : List (Fm PTm 1)) ⊢[PRAAx] prime p :=
    prime_num 3 1 (by decide) (by decide) (by decide)
  constructor
  · intro j w
    have ctx := prepend (source j w) nil
    refine close (maximal M x) ctx ?_
    have e := RationalQuadraticExponential.taylor_agreement p (d+d) d (inst2 T j (var 0)) (inst2 K j (var 0))
      (inst2 G j (var 0)) hp.wk (item ctx 0)
    exact RationalPrimeDivisibility.integral_raise p d (d+d) _ hp.wk (le_add_right d d) e.andE₁
  intro hd
  obtain ⟨S,W,read⟩ := data hd
  refine ⟨S,W,?_⟩
  intro V A H j w
  have ctx := prepend hd (prepend (source j w) (prepend (read j w) nil))
  have packet := (three_coefficients d S zero (item ctx 0)).andE₁
  refine close (maximal M x) ctx ((mul_pair_congr q D R S (.eqRefl _) (item ctx 2)).eqTrans ?_)
  exact taylor_target p D D d R S _ _ _ _ _ hp.wk.wk.wk (item ctx 0) packet (item ctx 1)

#print axioms three_source_of_taylor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
