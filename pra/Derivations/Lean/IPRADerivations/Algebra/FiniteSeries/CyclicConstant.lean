import IPRADerivations.Algebra.FiniteSeries.CyclicSteps
import IPRADerivations.Algebra.FiniteSeries.CyclicDifferences
import IPRADerivations.Algebra.FiniteSeries.CyclicTensorModel
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection

/-! # The constant coefficient of the cyclic difference polynomial

A shift by m/p contributes no constant term as long as p is fresh.
The zero shift survives each successive subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open CoordinateCoefficients MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sum_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le not_dvd_num)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_power_constant (q m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] entry (coeffPower q m (weightedRoot q one one) zero (basis q m one) i) zero ≐
      eqb zero (rem i m) := by
  have pos := le_trans Common.one_le_two hm
  have rel := weighted_root_lt q one m one (le_trans Common.one_le_two hq) pos
  have root := cyclic_packet_root q m hq hm
  have basisEq := (root_power_rem _ _ _ _ _ _ i root).eqTrans
    (generator_power q m _ _ _ hq hm rel (Combinatorics.LegendreDigits.dm (Common.pos_of_one_le pos) i).andE₂)
  exact (entry_congr basisEq (.eqRefl zero)).eqTrans (basis_at _ _ _ _ hq pos)

omit [ModularCoefficients] [MonicCoefficients] in
theorem difference_constant (q m A B v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le v one)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ v) (hb : Γ ⊢[PRAAx] entry B zero ≐ zero) :
    Γ ⊢[PRAAx] entry (coeffAdd q m A (coeffScale q m (pred q) B)) zero ≐ v := by
  rw [coordinate_add,coordinate_scale]
  refine (sum_vector_at _ _ _ _ _ hm).eqTrans ?_
  have e := scalar_vector_at q m (pred q) B zero hm
  ipra_rw [ha,e,hb,mul_zero,rem_zero,add_zero] using [subst_entry,rem]
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hq) (lt_of_le_of_lt hv hq)).andE₂

theorem cyclic_difference_constant (q : PTm n) {m : ℕ} (hm : 2 ≤ m)
    (hq : Γ ⊢[PRAAx] le two q) (ps : List ℕ) (nodup : ps.Nodup)
    (pr : ∀ p ∈ ps, Nat.Prime p ∧ p ∣ m) (x : ℕ) (unused : unusedSteps m x ps)
    (i : PTm n) (hi : Γ ⊢[PRAAx] i ≐ num x) :
    let D := (num m : PTm n)
    let A := powerDifferences q D (weightedRoot q one one) zero (basis q D one) (ps.map (m / ·)) i
    Γ ⊢[PRAAx] entry A zero ≐ eqb zero (rem i D) := by
  induction ps generalizing x i with
  | nil => exact cyclic_power_constant _ _ _ hq (num_le hm)
  | cons p ps ih =>
    have h := pr p List.mem_cons_self
    have rest := fun r (hr : r ∈ ps) => pr r (List.mem_cons_of_mem p hr)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    obtain ⟨miss,next⟩ := unused_steps_next (by omega) h.1 h.2 fresh (fun r hr => (rest r hr).1) unused
    have index : Γ ⊢[PRAAx] i + num (m/p) ≐ num (x + m/p) := by
      refine (congrAdd hi (.eqRefl _)).eqTrans ?_
      apply deriveNat
      ipra_simps
      simp
    refine difference_constant _ _ _ _ _ hq (num_le (a := 1) (by omega)) (Common.eqb_le_one _ _)
      (ih nd rest x (fun r hr => unused r (List.mem_cons_of_mem p hr)) i hi) ?_
    refine (ih nd rest _ next _ index).eqTrans (eqb_of_ne (.impI ?_))
    exact not_dvd_num (x + m/p) m (by omega) (fun e => miss (Nat.dvd_of_mod_eq_zero e)) (.eqRefl _)
      ((congrAp2 remF index.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0.eqSymm)

theorem cyclic_differences_one (q : PTm n) {m : ℕ} (hm : 2 ≤ m)
    (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] entry (cyclicDifferences q m) zero ≐ one := by
  have pr (p : ℕ) (mem : p ∈ m.primeFactorsList.dedup) :=
    (Nat.mem_primeFactorsList (by omega : m ≠ 0)).mp (List.mem_dedup.mp mem)
  refine (cyclic_difference_constant q hm hq _ (List.nodup_dedup _) pr 0
    (unused_steps_zero _ _ (fun p mem => (pr p mem).1)) zero (.eqRefl _)).eqTrans ?_
  exact eqb_of_eq (rem_zero _).eqSymm

#print axioms cyclic_power_constant
#print axioms difference_constant
#print axioms cyclic_difference_constant
#print axioms cyclic_differences_one

end LeanProofs.IPRA.Algebra.FiniteSeries
