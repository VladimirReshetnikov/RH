import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicReturn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeNetwork

/-! # The exponent at three in the base packet

Only the cyclic polynomial and the slope coefficients are needed.
Neither the auxiliary root nor the choice of presentation of either
quadratic extension occurs in the resulting exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Algebra
open MinorSubst (volume)
open ModularArithmetic (frameInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeExponent (a : FamilyNetwork n) (b d S : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let q := pw p (d+d)
  let D := inertDegree p
  let z := threeNetwork a
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  let u := pred q * primePowerInverse p (d+d) two
  tracedSum slopeProgram q D (weightedRoot q p u) S d (volume z.Q b z.m) z.Q H K
    (frameInverse p H one) (b*z.m) (H*(one*one)) (threeCoefficients d S zero).1

theorem three_exponent (a : FamilyNetwork n) (b d S s t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] (threeResult a b d S s t).2 ≐ threeExponent a b d S := by
  let p : PTm n := num 3
  let H : PTm n := num 5
  let q := pw p (d+d)
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork a
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  let u := pred q * primePowerInverse p (d+d) two
  let x := quarticData q p D s t u
  let y := quarticReturn q p D S s u
  have hm : Γ ⊢[PRAAx] le two H := num_le (a := 2) (b := 5) (by decide)
  have hq := (three_coefficients d S s hd).andE₁.andE₂.andE₁
  have maps := quartic_split_linear q p D S s t u hq inert_three_width
  have root := quartic_separation q (d+d) s t (le_trans hd (le_add_right d d)) (.eqRefl _)
  have fit : Γ ⊢[PRAAx] le (volume z.Q b z.m) (z.Q*(b*z.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  exact observed_trace quarticEmbedding quarticRetraction slopeProgram q D (weightedRoot q p u) S
    F (quarticRelation q p D s u) t (quarticFifth q p D (d+d) s t) d (volume z.Q b z.m) z.Q H K
    (frameInverse p H one) (b*z.m) (H*(one*one)) x y (threeCoefficients d S s).1
    hq hm fit root maps.andE₁ maps.andE₂.andE₂

#print axioms three_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
