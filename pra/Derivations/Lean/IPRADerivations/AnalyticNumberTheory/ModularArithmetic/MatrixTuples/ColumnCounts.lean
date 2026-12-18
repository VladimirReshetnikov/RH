import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnChoices

/-! # Counting ordered independent lists over a prime field

The recurrence uses the actual digits of the packed column code,
so it also counts the full square matrices when the length equals N. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.HighDigitSum (terms high_sum)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_succ rank_zero)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i : PTm n}

def count (p N i : PTm n) := rank keep (pw (pw p N) i) (data p N i)

ipra_subst count [rank,subst_ap2,subst_data]

theorem count_zero (p N : PTm n) : Γ ⊢[PRAAx] count p N zero ≐ one := by
  unfold count rank
  refine (congrAp2 _ (pw_zero _) (.eqRefl _)).eqTrans ((rank_succ _ _ _).eqTrans ?_)
  exact (congrAdd (rank_zero _ _) (sg_of_ne (nz_of_one (kept (empty _ _ _ _))))).eqTrans (zero_add _)

theorem count_succ (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] count p N (succ i) ≐ count p N i * monus (pw p N) (pw p i) := by
  unfold count rank
  refine (congrAp2 _ (pw_succ _ _) (.eqRefl _)).eqTrans ((high_sum _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_) (mul_comm _ _)
  ipra_enter [ht] with [hp,hi] using [Fermat.subst_prime,subst_data]
  rw [inst2_sgB]
  exact (pB_at _ _ _ _).eqTrans (choices hp hi ht)

def choicesBody : PTm 2 :=
  monus (pw (fstT (var 1)) (sndT (var 1))) (pw (fstT (var 1)) (var 0))

theorem choices_at (p N i : PTm n) :
    Γ ⊢[PRAAx] inst2 choicesBody i (pairT p N) ≐ monus (pw p N) (pw p i) := by
  ipra_eval [choicesBody]

theorem count_product (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] count p N i ≐ ap2 (prodF choicesBody) i (pairT p N) := by
  ipra_induct_upto i using [subst_count]
  · exact (count_zero _ _).eqTrans (prod_zero _ _).eqSymm
  ipra_step [ih,hj] with [hp,hi] using [Fermat.subst_prime]
  exact (count_succ hp (lt_of_lt_of_le hj hi)).eqTrans
    ((congrMul ih (choices_at _ _ _).eqSymm).eqTrans (prod_succ _ _ _).eqSymm)

#print axioms count_succ
#print axioms count_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
