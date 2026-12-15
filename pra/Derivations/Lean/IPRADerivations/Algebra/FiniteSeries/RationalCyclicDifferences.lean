import IPRADerivations.Algebra.FiniteSeries.CyclicConstant
import IPRADerivations.Algebra.FiniteAlgebra.RationalDifference
import IPRADerivations.Algebra.FiniteSeries.RationalTraceEntry

/-! # Rational coordinates for the finite-difference selector

Take the constant coordinate only after cyclic multiplication.
This read uses no denominators beyond those of the original table. -/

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
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply_guard)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (subst_num)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def rationalDifferences (m : PTm n) : List ℕ → PTm n → PTm n
  | [], i => rationalBasis m (rem i m)
  | t :: ts, i => rationalDifference m (rationalDifferences m ts i)
      (rationalDifferences m ts (i + num t))

omit [Coefficients] in
theorem subst_rationalDifferences {l : ℕ} (σ : Fin n → PTm l) (m : PTm n) (ts : List ℕ) (i : PTm n) :
    Syn.subst σ (rationalDifferences m ts i) =
      rationalDifferences (Syn.subst σ m) ts (Syn.subst σ i) := by
  induction ts generalizing i with
  | nil => simp only [rationalDifferences,subst_rationalBasis,rem,subst_ap2]
  | cons t ts ih =>
    simp only [rationalDifferences,subst_rationalDifference,PTm.subst_add,subst_num,ih]

def rationalCyclicRead (M : ℕ) (m Y : PTm n) :=
  entry (rationalProduct (cyclicTensor m) m Y (rationalDifferences m (cyclicSteps M) zero)) zero
omit [Coefficients] in
ipra_subst rationalCyclicRead [subst_entry,subst_rationalProduct,subst_cyclicTensor,subst_rationalDifferences]

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]

theorem cleared_differences (p k m : PTm n) (ts : List ℕ) (i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hm : Γ ⊢[PRAAx] le two m) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k one m (rationalDifferences m ts i)
      (powerDifferences q m (weightedRoot q one one) zero (basis q m one) ts i) := by
  intro q
  induction ts generalizing i with
  | nil =>
    have pos := le_trans Common.one_le_two hm
    have rel := weighted_root_lt q one m one (le_trans Common.one_le_two hq) pos
    have root := cyclic_packet_root q m hq hm
    have eq := (root_power_rem _ _ _ _ _ _ i root).eqTrans
      (generator_power q m _ _ _ hq hm rel (Combinatorics.LegendreDigits.dm (Common.pos_of_one_le pos) i).andE₂)
    exact cleared_table_congr (.eqRefl _) eq (cleared_basis _ _ q _ _ hp hq)
  | cons t ts ih =>
    simp only [rationalDifferences,powerDifferences,coordinate_add,coordinate_scale]
    exact cleared_difference p k one m _ _ _ _ hp (ih i) (ih (i + num t))

theorem scaled_entry_cyclic_read [PackedMonicCoefficients] (p k F R S X i m Y A a : PTm n) {M : ℕ}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] m ≐ num M)
    (h : Γ ⊢[PRAAx] clearedTable p k (pw p i) m Y A)
    (ha : Γ ⊢[PRAAx] a ≐ coeffScale (pw p k) F (cyclicRead (pw p k) m A (cyclicDifferences (pw p k) M))
      (coeffPower (pw p k) F R S X i)) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (rationalCyclicRead M m Y) a := by
  have weight : Γ ⊢[PRAAx] clearedTable p k one m
      (rationalDifferences m (cyclicSteps M) zero) (cyclicDifferences (pw p k) M) := by
    ipra_rw [size] using [subst_clearedTable,subst_rationalDifferences]
    exact cleared_differences p k _ _ _ hp hq (le_congr (.eqRefl _) size hm)
  have data := cleared_cyclic_product p k _ _ _ _ _ _ _ hp hq hm h weight
  ipra_rw [Common.mul_one_right] at data using [subst_clearedTable]
  have head := cleared_table_at _ _ _ _ _ _ _ data (le_trans Common.one_le_two hm)
  exact scaled_entry_of_agreement _ _ _ _ _ _ _ _ _ _ hp
    (integral_of_scalar_agreement hp (multiply_guard _ _) (nat_integral _ _ hp) head) head ha

#print axioms subst_rationalDifferences
#print axioms cleared_differences
#print axioms scaled_entry_cyclic_read

end LeanProofs.IPRA.Algebra.FiniteSeries
