import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.RootCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSingularEnumeration

/-! Enumerate the linear factors of X^M - 1 by their constant
terms. The filtered size is the existing root count, so at most
M slots are needed, also when the characteristic divides M. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def roots (p M : PTm n) := pairT p (pairT M (monus p one))
def length (p M : PTm n) := size linB p (roots p M)
def constant (p M i : PTm n) := sel linB i p (roots p M)
def position (p M a : PTm n) := size linB a (roots p M)

ipra_subst roots
ipra_subst length
ipra_subst constant [sel,wit]
ipra_subst position

private theorem bit (p M a : PTm n) :
    Γ ⊢[PRAAx] le (inst2 linB a (roots p M)) one :=
  le_congr (lin_term _ _ _ _).eqSymm (.eqRefl _) (divides_le_one _ _ _ _ _)

theorem roots_eq (p M : PTm n) :
    Γ ⊢[PRAAx] length p M ≐ rootCount p M (monus p one) := by
  unfold length size Foundations.FilteredEnumeration.rank rootCount
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] using [subst_roots]
  rw [inst2_sgB]
  ipra_scope a sh Δ shifting [p,M]
  have b := bit (Γ := Δ) p' M' a
  ipra_cases (lt_or_le zero (inst2 linB a (roots p' M'))) as [h,h] with [b]
  · exact (sg_of_ne (OrderTactics.ne_zero_of_one_le h)).eqTrans (le_antisymm h b)
  · exact (sg_of_zero (le_antisymm h (zero_le _))).eqTrans (le_antisymm h (zero_le _)).eqSymm

theorem roots_le (p M : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le (length p M) M := by
  have w := pred_word_lt (le_trans Common.one_le_two hp.andE₁)
  exact le_congr (roots_eq p M).eqSymm (.eqRefl _)
    (count_le_deg hp.andE₁ (test_iff_prime.2 hp) (lt_of_lt_of_le w (le_base_pw hm)))

theorem root_at (p M i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] lt i (length p M)) :
    let a := constant p M i
    Γ ⊢[PRAAx] lt a p ⋏ rem (pw (rootOf p a) M) p ≐ one := by
  intro a
  ipra_obtain ⟨ha,h,_⟩ := sel_spec linB hi
  have b := le_antisymm (bit p M a) (OrderTactics.one_le_of_ne_zero h)
  exact .andI ha (pw_of_bit hp ha hm ((lin_term _ _ _ _).eqSymm.eqTrans b))

theorem locate (p M a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one M) (ha : Γ ⊢[PRAAx] lt a p)
    (h : Γ ⊢[PRAAx] rem (pw (rootOf p a) M) p ≐ one) :
    let i := position p M a
    Γ ⊢[PRAAx] lt i (length p M) ⋏ constant p M i ≐ a := by
  have e : Γ ⊢[PRAAx] inst2 linB a (roots p M) ≐ one :=
    (lin_term _ _ _ _).eqTrans (bit_of_pw hp ha hm h)
  have ne := SpreadSingular.nz_of_one e
  exact .andI (rank_lt_size _ ha ne) (sel_rank _ ha ne)

#print axioms roots_eq
#print axioms roots_le
#print axioms root_at
#print axioms locate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
