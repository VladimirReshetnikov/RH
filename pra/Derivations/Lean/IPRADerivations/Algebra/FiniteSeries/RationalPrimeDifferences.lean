import IPRADerivations.Algebra.FiniteSeries.CyclicPrimeSelector
import IPRADerivations.Algebra.FiniteAlgebra.RationalDifference
import IPRADerivations.Algebra.FiniteSeries.RationalTraceEntry

/-! # Rational coordinates of the internal prime difference product

Compute each shift by cyclic convolution with a basis vector.
All intermediate weights clear with denominator one. -/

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
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_zero select_one subst_select)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def rationalPrimeStep (m r Y : PTm n) :=
  let V := rationalBasis m (rem (quo m r) m)
  select (inst2 eB r m) Y (rationalDifference m Y (rationalProduct (cyclicTensor m) m Y V))
omit [Coefficients] in
ipra_subst rationalPrimeStep [subst_select,subst_inst2,subst_rationalDifference,subst_rationalProduct,
  subst_cyclicTensor,subst_rationalBasis,rem,quo]

private def start : PTm 1 := rationalBasis (var 0) zero
private def step : PTm 3 := rationalPrimeStep (var 2) (succ (var 0)) (var 1)

def rationalPrimeProduct (m i : PTm n) := ap2 (rec2 start step) i m
omit [Coefficients] in
ipra_subst rationalPrimeProduct [subst_ap2]

omit [Coefficients] in
theorem rational_prime_zero (m : PTm n) :
    Γ ⊢[PRAAx] rationalPrimeProduct m zero ≐ rationalBasis m zero := by
  refine (rec2_zero start step m).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start m ≐ _
  ipra_eval [inst1,start,subst_rationalBasis]

omit [Coefficients] in
theorem rational_prime_succ (m i : PTm n) :
    Γ ⊢[PRAAx] rationalPrimeProduct m (succ i) ≐ rationalPrimeStep m (succ i) (rationalPrimeProduct m i) := by
  refine (rec2_succ start step i m).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step i (rationalPrimeProduct m i) m ≐ _
  ipra_eval [step,subst_rationalPrimeStep]

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]

theorem cleared_cyclic_monomial (p k m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hm : Γ ⊢[PRAAx] le two m) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m (rem i m))
      (coeffPower q m (weightedRoot q one one) zero (basis q m one) i) := by
  intro q
  have pos := le_trans Common.one_le_two hm
  have rel := weighted_root_lt q one m one (le_trans Common.one_le_two hq) pos
  have root := cyclic_packet_root q m hq hm
  have eq := (root_power_rem _ _ _ _ _ _ i root).eqTrans
    (generator_power q m _ _ _ hq hm rel (Combinatorics.LegendreDigits.dm (Common.pos_of_one_le pos) i).andE₂)
  exact cleared_table_congr (.eqRefl _) eq (cleared_basis _ _ q _ _ hp hq)

variable [PackedMonicCoefficients]

theorem cleared_prime_step (p k m r Y A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hm : Γ ⊢[PRAAx] le two m)
    (h : Γ ⊢[PRAAx] clearedTable p k one m Y A) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k one m (rationalPrimeStep m r Y)
      (differenceFactor q m (weightedRoot q one one) zero (basis q m one) m r A) := by
  intro q
  unfold rationalPrimeStep
  ipra_rcases (prime_divisor_cases m r) as no | yes with [hp,hq,hm,h]
  · exact cleared_table_congr (select_zero _ _ _ no) (difference_skip _ _ _ _ _ _ _ _ no) h
  · have mul := cleared_cyclic_product p k _ _ _ _ _ _ _ hp hq hm h
      (cleared_cyclic_monomial p k m (quo m r) hp hq hm)
    ipra_rw [one_mul] at mul using [subst_clearedTable]
    refine cleared_table_congr (select_one _ _ _ (prime_divisor_mask _ _ yes.andE₁ yes.andE₂))
      (difference_take _ _ _ _ _ _ _ _ yes.andE₁ yes.andE₂) ?_
    rw [coordinate_add,coordinate_scale]
    exact cleared_difference _ _ _ _ _ _ _ _ hp h mul

theorem cleared_prime_product (p k m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] clearedTable p k one m (rationalPrimeProduct m i) (cyclicPrimeProduct (pw p k) m i) := by
  ipra_binduct i using [subst_clearedTable,subst_rationalPrimeProduct,subst_cyclicPrimeProduct,pw]
  · have base := cleared_cyclic_monomial p k m zero hp hq hm
    ipra_rw [rem_zero,coeff_power_zero] at base using [subst_clearedTable,subst_rationalBasis]
    exact cleared_table_congr (rational_prime_zero _) (prime_differences_zero _ _ _ _ _ _) base
  · ipra_step [ih] with [hp,hq,hm] using [subst_prime,subst_clearedTable,subst_rationalPrimeProduct,
      subst_cyclicPrimeProduct,pw]
    exact cleared_table_congr (rational_prime_succ _ _) (prime_differences_succ _ _ _ _ _ _ _)
      (cleared_prime_step _ _ _ _ _ _ hp hq hm ih)

def rationalPrimeRead (m Y : PTm n) :=
  entry (rationalProduct (cyclicTensor m) m Y (rationalPrimeProduct m m)) zero
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  [PackedMonicCoefficients] in
ipra_subst rationalPrimeRead [subst_entry,subst_rationalProduct,subst_cyclicTensor,subst_rationalPrimeProduct]

theorem scaled_entry_prime_read (p k F R S X i m Y A a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m)
    (h : Γ ⊢[PRAAx] clearedTable p k (pw p i) m Y A)
    (ha : Γ ⊢[PRAAx] a ≐ coeffScale (pw p k) F (cyclicRead (pw p k) m A (cyclicPrimeProduct (pw p k) m m))
      (coeffPower (pw p k) F R S X i)) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (rationalPrimeRead m Y) a := by
  have weight := cleared_prime_product p k m m hp hq hm
  have data := cleared_cyclic_product p k _ _ _ _ _ _ _ hp hq hm h weight
  ipra_rw [Common.mul_one_right] at data using [subst_clearedTable]
  have head := cleared_table_at _ _ _ _ _ _ _ data (le_trans Common.one_le_two hm)
  exact scaled_entry_of_agreement _ _ _ _ _ _ _ _ _ _ hp
    (integral_of_scalar_agreement hp (multiply_guard _ _) (nat_integral _ _ hp) head) head ha

#print axioms scaled_entry_prime_read
#print axioms rational_prime_zero
#print axioms rational_prime_succ
#print axioms cleared_cyclic_monomial
#print axioms cleared_prime_step
#print axioms cleared_prime_product

end LeanProofs.IPRA.Algebra.FiniteSeries
