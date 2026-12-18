import IPRADerivations.Core.LinearCombination
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonzeroSummand
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDotBound
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors

/-! # A summand with valuation no greater than the sum

Use the minimum-valuation scan on the summands. Nonvanishing of the
sum supplies both a valid index and a nonzero summand, without a
prior witness or a positivity hypothesis on the length. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_zero_of_zabs_eq_zero)
open RationalFiniteSum (sum witness_nonzero)
open RationalSignedPairing (dot dotBody dot_at)
open RationalDeterminantPrimeIntegral (integral integralTerms subst_integral)
open RationalPrimeSumFloor (atLeast sum_floor)
open RationalPrimeValuation (nonzero value congr_value value_multiply)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N x : PTm n} {f : PTm 2}

theorem witness_of_sum (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (sum f N x)) :
    let j := minValScan f p N x
    Γ ⊢[PRAAx] lt j N ⋏ nonzero (inst2 f j x) ⋏
      zle (value p (inst2 f j x)) (value p (sum f N x)) := by
  let i := RationalFiniteSum.witness f N x
  have seed := witness_nonzero (Γ := Γ) (F := f) (N := N) (x := x)
    (.impI (not_nonzero_of_rationalEq_zero Prf.hyp0 nz.wk))
  have live : Γ ⊢[PRAAx] nonzero (inst2 f i x) := by
    ipra_cases zero_or_succ (zabs (numeratorOf (inst2 f i x))) as [zero,yes] with [seed]
    · exact .botE _ (seed.andE₂.impE (rationalEq_zero_of_zabs_eq_zero zero))
    exact Common.one_le_of_pos yes
  have a := minValScan_spec f p N x i seed.andE₁ live
  exact .andI a.andE₁ (.andI a.andE₂.andE₁
    ((sum_floor f p N x (value p (inst2 f (minValScan f p N x) x)) hp (by
      change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ atLeast (Syn.shift p)
        (ZT.subst (fun i => var i.succ) (value p (inst2 f (minValScan f p N x) x)))
        (inst2 f (var 0) (Syn.shift x)))
      rw [RationalPrimeValuation.subst_value,subst_inst2]
      exact a.andE₂.andE₂)).impE nz))

/-- A common normalization is harmless even when its denominator
is divisible by the test prime. -/
theorem witness_of_scaled_sum {y c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero y) (eq : Γ ⊢[PRAAx] rationalEq y (multiply (sum f N x) c)) :
    let j := minValScan f p N x
    let t := multiply (inst2 f j x) c
    Γ ⊢[PRAAx] lt j N ⋏ nonzero t ⋏ zle (value p t) (value p y) := by
  have a := RationalPrimeFactors.values p _ _ _ hp nz eq
  have h := witness_of_sum hp a.andE₁
  have u := value_multiply p _ _ hp h.andE₂.andE₁ a.andE₂.andE₁
  refine .andI h.andE₁ (.andI u.andE₁ ?_)
  ipra_zle zsl h.andE₂.andE₂ with ZT.toZ_eq a.andE₂.andE₂ - ZT.toZ_eq u.andE₂

/-- A nonzero integral linear combination detects at least one term
of no greater valuation. The chosen index depends only on the original
family, so a single scan works for every set of integral weights. -/
theorem witness_of_dot {w : PTm 2} {u y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero y) (eq : Γ ⊢[PRAAx] rationalEq (dot f w N x u) y)
    (int : Γ ⊢[PRAAx] integralTerms w p u N) :
    let j := minValScan f p N x
    Γ ⊢[PRAAx] lt j N ⋏ nonzero (inst2 f j x) ⋏
      zle (value p (inst2 f j x)) (value p y) := by
  have v := congr_value p _ _ hp nz eq
  unfold dot at v
  have a := witness_of_sum (f := dotBody f w) (N := N) (x := pairT x u) hp v.andE₁
  let i := minValScan (dotBody f w) p N (pairT x u)
  have b := RationalPrimeFactors.values p _ _ _ hp a.andE₂.andE₁ (rationalEq_of_eq (dot_at f w x u i))
  have wi : Γ ⊢[PRAAx] integral p (inst2 w i u) := by
    ipra_elim int at i with [a.andE₁] using [integralTerms,subst_integral,subst_inst2]
  have c := (atLeast_zero_of_integral hp wi).impE b.andE₂.andE₁
  have z := minValScan_nonzero f p N x i a.andE₁ b.andE₁
  have t := minValScan_min f p N x i z a.andE₁ b.andE₁
  refine .andI (minValScan_bound f p N x (le_trans (Common.one_le_succ i) a.andE₁)) (.andI z ?_)
  ipra_zle zsl t + zsl c + zsl a.andE₂.andE₂ with ZT.toZ_eq b.andE₂.andE₂ - ZT.toZ_eq v.andE₂

#print axioms witness_of_sum
#print axioms witness_of_scaled_sum
#print axioms witness_of_dot

end LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder
