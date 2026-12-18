import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSurvivors
import IPRADerivations.Foundations.PowerStaircase

/-! # Factoring the order of the general linear group

Each choice p^N − p^i contributes a power p^i and a factor
p^(N−i) − 1. Multiplying by the unused initial factors keeps
the latter product in increasing order throughout the induction. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase stair_succ subst_staircase)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i : PTm n}

def factors : PTm 2 := monus (pw (var 1) (succ (var 0))) one

/-- The product of the terms p^j − 1 for 1 ≤ j ≤ i. -/
def reduced (p i : PTm n) := ap2 (prodF factors) i p

ipra_subst reduced [subst_ap2]

theorem reduced_zero (p : PTm n) : Γ ⊢[PRAAx] reduced p zero ≐ one := prod_zero _ _

theorem reduced_succ (p i : PTm n) :
    Γ ⊢[PRAAx] reduced p (succ i) ≐ reduced p i * monus (pw p (succ i)) one := by
  simpa [reduced,factors] using prod_succ (Γ := Γ) factors i p

theorem reduced_last (p : PTm n) (h : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] reduced p N ≐ reduced p (pred N) * monus (pw p N) one := by
  have e := Common.pos_of_one_le h
  exact (congrAp2 (prodF factors) e (.eqRefl p)).eqTrans ((reduced_succ p _).eqTrans
    (congrMul (.eqRefl _) (congrMonus (congrAp2 powF e.eqSymm (.eqRefl p)) (.eqRefl _))))

theorem choice_factor (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] monus (pw p N) (pw p i) ≐ pw p i * monus (pw p (monus N i)) one := by
  refine Common.monus_of_eq ((congrAp2 powF (eq_add_of_le hi) (.eqRefl p)).eqTrans
    ((pw_add _ _ _).eqTrans ?_))
  refine (congrMul (.eqRefl _) (eq_add_of_le (pw_one_le hp _))).eqTrans ?_
  ipra_ring

private theorem unused (p : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] reduced p (monus N i) ≐
      reduced p (monus N (succ i)) * monus (pw p (monus N i)) one := by
  ipra_rw [Common.monus_succ_of_lt hi] using [subst_reduced]
  exact reduced_succ _ _

theorem count_factors (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] count p N i * reduced p (monus N i) ≐ staircase p i * reduced p N := by
  ipra_induct_upto i using [subst_count,subst_reduced,subst_staircase]
  · unfold staircase
    ipra_rw [count_zero,monus_zero,prod_zero] using [subst_reduced]
  ipra_step [ih,hj] with [hp,hi] using [Fermat.subst_prime,subst_count,subst_reduced,subst_staircase]
  have h := lt_of_lt_of_le hj hi
  ipra_rw [count_succ hp h,choice_factor (le_trans Common.one_le_two hp.andE₁) (le_of_lt h),stair_succ]
  ipra_scope j sh Δ shifting [p]
  ipra_rw [unused p' h] at ih
  refine Prf.eqTrans ?_ ((congrMul ih (.eqRefl (pw p' j))).eqTrans ?_)
  all_goals
    dsimp only [p',j,Syn.shift]
    ipra_ring

theorem order (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] survivors p N one ≐ staircase p N * reduced p N := by
  have h := count_factors hp (le_refl N)
  ipra_rw [monus_self,reduced_zero,Common.mul_one_right] at h using [subst_reduced]
  exact (survivors_eq_count hp hn).eqTrans h

theorem order_last (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] survivors p N one ≐ staircase p N * monus (pw p N) one * reduced p (pred N) := by
  refine (order hp hn).eqTrans ((congrMul (.eqRefl _) (reduced_last _ hn)).eqTrans ?_)
  ipra_ring

#print axioms count_factors
#print axioms order_last

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
