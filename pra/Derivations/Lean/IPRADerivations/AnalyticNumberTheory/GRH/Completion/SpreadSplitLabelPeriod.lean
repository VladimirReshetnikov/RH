import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelNecklace
import IPRADerivations.DiophantineNumberTheory.GaussProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler

/-! A primitive exponent has exactly N distinct rotations.
Two slots i < j < N would give p^i < p^j < p^N − 1,
so equality after cancelling the unit is impossible. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

private theorem growth (p i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx] le (pw p i*two) (pw p j) :=
  le_trans (mul_le_mul_left _ hp)
    (le_congr (pw_succ _ _) (.eqRefl _) (pw_le_pw_exp (le_trans Common.one_le_two hp) h))

theorem separate (p m N a i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (u : Γ ⊢[PRAAx] gcd a m ≐ one) (h : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] neg (rotate p m a i ≐ rotate p m a j) := by
  have pos : Γ ⊢[PRAAx] le one (pw p i) := by ipra_pos with [hp]
  have large := growth p i j hp h
  have wide := growth p j N hp hj
  have small : Γ ⊢[PRAAx] lt (pw p i) (pw p j) := by ipra_le! with [pos,large]
  have bound : Γ ⊢[PRAAx] lt (pw p j) m := by ipra_le! with [small,pos,wide,q]
  have hm : Γ ⊢[PRAAx] le two m := by ipra_le! with [small,bound]
  ipra_enter [e] with [hm,small,bound,u]
  have same := DiophantineNumberTheory.GaussProduct.cancel_unit hm u e
  have r := (Euler.rem_small hm (lt_of_lt_of_le small (le_of_lt bound))).eqSymm.eqTrans
    (same.eqTrans (Euler.rem_small hm bound))
  exact (Common.ne_of_lt small).impE r

theorem free (p m N a i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (u : Γ ⊢[PRAAx] gcd a m ≐ one) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] rotate p m a i ≐ rotate p m a j) : Γ ⊢[PRAAx] i ≐ j := by
  ipra_cases (lt_or_le i j) as [h,h] with [hp,q,u,hi,hj,e]
  · exact .botE _ ((separate _ _ _ _ _ _ hp q u h hj).impE e)
  ipra_cases (lt_or_le j i) as [k,k] with [hp,q,u,hi,e,h]
  · exact .botE _ ((separate _ _ _ _ _ _ hp q u k hi).impE e.eqSymm)
  · exact le_antisymm k h

theorem slot_rotate (p m N a j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (u : Γ ⊢[PRAAx] gcd a m ≐ one) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] slot p m N a (rotate p m a j) ≐ j := by
  ipra_obtain ⟨hi,e⟩ := slot_at _ _ _ _ _ (in_orbit p m N a _ _ hj (.eqRefl _))
  exact free _ _ _ _ _ _ hp q u hi hj e

#print axioms separate
#print axioms free
#print axioms slot_rotate

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
