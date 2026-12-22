import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.MaximalSquareFactor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.Core.InductTactics

/-! The cofactor of the maximal square divisor is squarefree in the
literal Möbius-count convention used by the Jacobi evaluator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.MaximalSquareFactor

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (sq sqB inst2_sq)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP_01 prime_of_isP)
open LeanProofs.IPRA.Signum (sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bounded repeated-prime count vanishes at every cutoff for the
cofactor left after removing the maximal square. -/
theorem squarefree_count (m N : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] sq N (kernel m) ≐ zero := by
  apply sum_zero_of_all sqB (kernel m) _ N
  ipra_enter with [hm] using [subst_kernel]
  let p : PTm (n+1) := var 0
  let M := Syn.shift m
  rw [inst2_sq]
  ipra_cases (isP_01 p) as [composite, primeBit] with [hm]
  · exact mul_eq_zero_of_left composite
  · let Δ := (Valuation.isP p ≐ one) :: Γ.map Fm.shift
    have hp := (prime_of_isP primeBit).andE₁
    have valuation : Δ ⊢[PRAAx] le (val p (kernel M)) one := by
      ipra_cases (lt_or_le one (val p (kernel M))) as [twice, atMost] with [hp, hm]
      · have divide := ValuationAdd.dvd_of_le_val hp twice
        exact .botE _ ((no_square_divisor M p hm hp).impE
          (dvd_congr_left ((pw_succ p one).eqTrans (congrMul (pw_one p) (.eqRefl p))) divide))
      · exact atMost
    exact mul_eq_zero_of_right ((Common.congrSg valuation).eqTrans sg_zero)

/-- The computed decomposition with the exact squarefree predicate
used to peel the prime factors of a Jacobi denominator. -/
theorem squarefree_decomposition (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    let d := kernel m
    let b := squareRoot m
    Γ ⊢[PRAAx] (m ≐ d*(b*b)) ⋏ le one d ⋏ le one b ⋏ (sq (succ d) d ≐ zero) := by
  intro d b
  ipra_obtain ⟨factor, hd, hb⟩ := square_divisor m hm
  exact .andI factor (.andI hd (.andI hb (squarefree_count m (succ d) hm)))

#print axioms squarefree_decomposition

end LeanProofs.IPRA.AnalyticNumberTheory.MaximalSquareFactor
