import IPRADerivations.AnalyticNumberTheory.Primes.Bertrand.BertrandPostulate
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.PrimeNumerals
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Selecting an odd prime above a fifth power

Bertrand's bounded search works at every fifth power from 2⁵ onward.
At 1 the only odd prime allowed by the upper bound is 3. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.BertrandRank

open_ipra exports
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open BertrandSearch (witness)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeRank (x : PTm n) : PTm n :=
  sel (eqb one x) (num 3) (witness (pw x (num 5)))

ipra_subst primeRank [sel,subst_eqb,witness,wit,Search.mu,BertrandSearch.limit,pw,subst_ap2]

theorem interval (y : PTm n) (hy : Γ ⊢[PRAAx] le (two+two) y) :
    Γ ⊢[PRAAx] BertrandSearch.spec y := by
  have opened : ([] : List (Fm PTm 1)) ⊢[PRAAx] BertrandSearch.goalBody :=
    BertrandPostulate.bertrand.allOpen
  have h : Γ ⊢[PRAAx] le (two+two) y ⟶ BertrandSearch.spec y := by
    simpa [BertrandSearch.goalBody,BertrandSearch.spec,witness,wit,Search.mu,
      BertrandSearch.limit,two,Fermat.subst_prime] using inst (Γ := Γ) opened (![y] : Fin 1 → PTm n)
  exact h.impE hy

theorem odd_of_prime_gt_two {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (gt : Γ ⊢[PRAAx] lt two p) :
    Γ ⊢[PRAAx] rem p two ≐ one := by
  ipra_cases (zero_or_succ (rem p two)) as [even,pos] with [hp,gt]
  · exact .botE _ ((Common.ne_of_lt gt).impE (prime_eq_of_dvd hp (le_refl two) even))
  · exact le_antisymm (Order.le_of_lt_succ (div_mod p one).andE₂) (Common.one_le_of_pos pos)

theorem primeRank_spec (x : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] lt (pw x (num 5)) (primeRank x) ⋏
      le (primeRank x) (num 3*pw x (num 5)) ⋏
      prime (primeRank x) ⋏ rem (primeRank x) two ≐ one := by
  ipra_cases (lt_or_eq_of_le hx) as [big,small]
  · have h₄ : (lt one x :: Γ) ⊢[PRAAx] le (two+two) (pw x (num 5)) := by
      refine le_trans ?_ (pw_le_pw (num 5) (a := two) big)
      refine le_congr (.eqRefl _) (pw_numeral 2 5).eqSymm ?_
      change (lt one x :: Γ) ⊢[PRAAx] le (two+two) (num 32)
      ipra_le!
    have h := interval _ h₄
    have eq : (lt one x :: Γ) ⊢[PRAAx] primeRank x ≐ witness (pw x (num 5)) :=
      sel_zero (eqb_zero_of_lt big)
    ipra_rw [eq] using [Fermat.subst_prime]
    have hi := le_trans (le_of_lt h.andE₂.andE₂)
      (le_trans (Common.monus_le_self (two*pw x (num 5)) two)
        (mul_le_mul_right _ (le_succ_self two)))
    have gt := lt_of_le_of_lt (le_trans (le_add_right two two) h₄) h.andE₁
    exact .andI h.andE₁ (.andI hi (.andI h.andE₂.andE₁ (odd_of_prime_gt_two h.andE₂.andE₁ gt)))
  · have eq : ((one ≐ x) :: Γ) ⊢[PRAAx] primeRank x ≐ num 3 := sel_one (eqb_of_eq small)
    ipra_rw [eq,← small,pw_base_one] using [Fermat.subst_prime]
    exact .andI (by ipra_le!) (.andI (by ipra_le!)
      (.andI PrimeNumerals.p3 (odd_of_prime_gt_two PrimeNumerals.p3 (by ipra_le!))))

#print axioms primeRank_spec

end LeanProofs.IPRA.AnalyticNumberTheory.BertrandRank
