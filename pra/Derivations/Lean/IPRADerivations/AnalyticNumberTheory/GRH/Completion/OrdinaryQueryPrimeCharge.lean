import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointTotal
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePowerEntry
import IPRADerivations.Core.IntegerEquality

/-! # The exact reduction in charge from a power of a prime

Use a fixed scale for both sides. The comparison is at the price
of the chosen rational, including in the reference sum with scalar one. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (one_value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (primePower prime_power_entry singleEntry single_entry_total
  total_eq_in_model total_combine combine_at Scale total)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalOriginalPrimeExponent (SourceData)

theorem joint_prime_entry {Γ : List (Fm PTm 1)} (z : SourceData) (P τ d r e q n p : PTm 1)
    (hq : Γ ⊢[PRAAx] prime q) (hp : Γ ⊢[PRAAx] prime p) :
    let R := jointCharge z P τ d r e (scalarPower (primePower q n) P)
    let B := jointCharge z P τ d r e scalarOne
    let T := singleEntry q (ZT.ofNat n)
    Γ ⊢[PRAAx] ZT.eq (B.val p (var 0)) ((SignedPrimeHeight.combine R T P).val p (var 0)) := by
  intro R B T
  have sum := combine_at (Δ := Γ) R T P p (var 0)
  rw [at_variable] at sum
  have eq := prime_power_entry n P hp hq
  unfold B
  rw [joint_charge_at]
  unfold R at sum
  rw [joint_charge_at] at sum
  ipra_lc [R,T] -ZT.toZ_eq sum + ZT.toZ_eq eq - ZT.toZ_eq (one_value p hp).andE₂

theorem joint_prime_total {M : PRAModel} {x : M.V} {S : Scale} {j l : PTm 1}
    (gen : Generated M x) (hw : S.w = column j l)
    (z : SourceData) (P τ d r e q n : PTm 1) (hq : prime q ∈ theory M x)
    (hi : lt q S.N ∈ theory M x) :
    let R := jointCharge z P τ d r e (scalarPower (primePower q n) P)
    let B := jointCharge z P τ d r e scalarOne
    ZT.eq (total S B) (total S R+ZT.ofNat (P*inst2 S.w q (var 0)*n)) ∈ theory M x := by
  intro R B
  let T := singleEntry q (ZT.ofNat n)
  have same := total_eq_in_model gen hw B (SignedPrimeHeight.combine R T P) (by
    intro p _ hp
    ipra_derive [hq,hp]
    exact joint_prime_entry z P τ d r e q n p hq hp)
  ipra_derive [same,hi]
  have eval := single_entry_total S q (ZT.ofNat n) hi
  have h := ZT.eq_trans same (total_combine S R T P)
  ipra_lc [T] ZT.toZ_eq h + 𝔞 P*ZT.toZ_eq eval

#print axioms joint_prime_entry
#print axioms joint_prime_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
