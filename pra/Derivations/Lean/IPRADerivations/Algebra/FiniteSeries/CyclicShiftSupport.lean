import IPRADerivations.Algebra.FiniteSeries.PrimeDifferenceAction

/-! # Support of the prime difference product in cyclic coordinates

After stage i only shifts annihilated by i! modulo m can contribute
to the constant term. It suffices to test the shifts below m. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_mul_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def shiftConstant (q m A x : PTm n) :=
  let R := weightedRoot q one one
  entry (coeffMul q m R zero A (coeffPower q m R zero (basis q m one) x)) zero
omit [Coefficients] in
ipra_subst shiftConstant [subst_entry,subst_coeffMul,subst_coeffPower,
  LeanProofs.IPRA.Algebra.PolynomialWords.subst_weightedRoot,
  LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis.subst_basis]

def shiftSupport (q m A i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    neg (dvd (Syn.shift m) (var 0 * fact (Syn.shift i))) ⟶
    shiftConstant (Syn.shift q) (Syn.shift m) (Syn.shift A) (var 0) ≐ zero)
omit [Coefficients] in
ipra_subst shiftSupport [subst_shiftConstant,dvd,fact,rem,Syn.shift_subst,Syn.subst_shift]

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]

theorem shift_support_at (q m A i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m)
    (h : Γ ⊢[PRAAx] shiftSupport q m A i) (miss : Γ ⊢[PRAAx] neg (dvd m (x * fact i))) :
    Γ ⊢[PRAAx] shiftConstant q m A x ≐ zero := by
  have pos := Common.pos_of_two_le hm
  have small := (LeanProofs.IPRA.Combinatorics.LegendreDigits.dm pos x).andE₂
  have root := cyclic_packet_root q m hq hm
  refine (entry_congr (mul_pair_congr _ _ _ _ (.eqRefl _)
    (root_power_rem _ _ _ _ _ _ _ root)) (.eqRefl _)).eqTrans ?_
  ipra_specialize h at (rem x m) as keep using [shiftSupport,subst_shiftConstant,dvd,fact,rem]
  refine (keep.impE small).impE (.impI (miss.wk.impE ?_))
  refine dvd_congr (mul_comm _ _) ?_
  exact (rem_mul_rem hm.wk (fact i) x).eqSymm.eqTrans (dvd_congr (mul_comm _ _) Prf.hyp0)

theorem shift_support_zero (q m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] shiftSupport q m (coeffUnit q m (weightedRoot q one one) zero) zero := by
  unfold shiftSupport
  ipra_enter [_hx,miss] with [hq,hm] using [subst_shiftConstant,dvd,rem,fact,subst_coeffUnit,
    LeanProofs.IPRA.Algebra.PolynomialWords.subst_weightedRoot]
  ipra_scope x sh Δ shifting [q,m]
  have pos := le_trans Common.one_le_two hm
  have rel := weighted_root_lt q' one m' one (le_trans Common.one_le_two hq) pos
  refine (entry_congr (coeff_power_unit _ _ _ _ _ _ hq pos rel) (.eqRefl _)).eqTrans ?_
  refine (cyclic_power_constant _ _ _ hq hm).eqTrans (eqb_of_ne (.impI (miss.wk.impE ?_)))
  have oneFact : Δ ⊢[PRAAx] x * fact zero ≐ x :=
    (congrMul (.eqRefl x) (fact_zero _)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))
  exact dvd_congr oneFact.wk.eqSymm Prf.hyp0.eqSymm

theorem shift_support_step (q m A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m)
    (h : Γ ⊢[PRAAx] shiftSupport q m A i) :
    let B := differenceFactor q m (weightedRoot q one one) zero (basis q m one) m (succ i) A
    Γ ⊢[PRAAx] shiftSupport q m B (succ i) := by
  dsimp only [shiftSupport]
  ipra_enter [_hx,miss] with [hq,hm,h] using [subst_shiftConstant,subst_shiftSupport,dvd,rem,fact,
    subst_differenceFactor,LeanProofs.IPRA.Algebra.PolynomialWords.subst_weightedRoot,
    LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis.subst_basis]
  ipra_scope x sh Δ shifting [q,m,A,i]
  have pos := le_trans Common.one_le_two hm
  have left := shift_support_at q' m' A' i' x hq hm h
    (.impI (miss.wk.impE (factorial_step_keep _ _ _ pos.wk .hyp0)))
  ipra_rcases (prime_divisor_cases m' (succ i')) as no | yes with [hq,hm,h,pos,left,miss]
  · ipra_rw [difference_skip _ _ _ _ _ _ _ _ no] using [subst_shiftConstant]
    exact left
  · have right := shift_support_at q' m' A' i' (x + quo m' (succ i')) hq hm h
      (.impI (miss.wk.impE (factorial_step_shift _ _ _ pos.wk yes.andE₂.wk .hyp0)))
    have rel := weighted_root_lt q' one m' one (le_trans Common.one_le_two hq) pos
    refine (entry_congr (difference_shift _ _ _ _ _ _ _ _ _ hq pos rel yes.andE₁ yes.andE₂)
      (.eqRefl _)).eqTrans ?_
    exact difference_constant _ _ _ _ _ hq pos (zero_le _) left right

theorem shift_support_constant (q m A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ one) (h : Γ ⊢[PRAAx] shiftSupport q m A i) :
    let B := differenceFactor q m (weightedRoot q one one) zero (basis q m one) m (succ i) A
    Γ ⊢[PRAAx] entry B zero ≐ one := by
  ipra_rcases (prime_divisor_cases m (succ i)) as no | yes with [hq,hm,ha,h]
  · exact (entry_congr (difference_skip _ _ _ _ _ _ _ _ no) (.eqRefl _)).eqTrans ha
  · have pos := le_trans Common.one_le_two hm
    have fresh := prime_step_fresh _ _ pos yes.andE₁ yes.andE₂
    refine (entry_congr (difference_take _ _ _ _ _ _ _ _ yes.andE₁ yes.andE₂) (.eqRefl _)).eqTrans ?_
    exact difference_constant _ _ _ _ _ hq pos (le_refl _) ha (shift_support_at q m A i _ hq hm h fresh)

def cyclicPrimeProduct (q m i : PTm n) :=
  primeDifferences q m (weightedRoot q one one) zero (basis q m one) m i
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] in
ipra_subst cyclicPrimeProduct [subst_primeDifferences,
  LeanProofs.IPRA.Algebra.PolynomialWords.subst_weightedRoot,
  LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis.subst_basis]

theorem cyclic_prime_support (q m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] entry (cyclicPrimeProduct q m i) zero ≐ one ⋏
      shiftSupport q m (cyclicPrimeProduct q m i) i := by
  ipra_binduct i using [subst_entry,subst_cyclicPrimeProduct,subst_shiftSupport]
  · unfold cyclicPrimeProduct
    ipra_rw [prime_differences_zero] using [subst_entry,subst_shiftSupport]
    refine .andI ?_ (shift_support_zero _ _ hq hm)
    exact (entry_congr (coeff_power_zero _ _ _ _ (basis q m one)).eqSymm (.eqRefl _)).eqTrans
      ((cyclic_power_constant _ _ _ hq hm).eqTrans (eqb_of_eq (rem_zero _).eqSymm))
  · ipra_step [ih] with [hq,hm] using [subst_entry,subst_cyclicPrimeProduct,subst_shiftSupport]
    unfold cyclicPrimeProduct
    ipra_rw [prime_differences_succ] using [subst_entry,subst_shiftSupport]
    exact .andI (shift_support_constant _ _ _ _ hq hm ih.andE₁ ih.andE₂)
      (shift_support_step _ _ _ _ hq hm ih.andE₂)

#print axioms shift_support_constant
#print axioms cyclic_prime_support
#print axioms shift_support_at
#print axioms shift_support_zero
#print axioms shift_support_step

end LeanProofs.IPRA.Algebra.FiniteSeries
