import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelOrbitCount

/-! Test a word for a zero at a unit exponent. E reads
the value of the word w at the power indexed by a, with zero
encoded by zero. No field properties of E are assumed here. -/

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

def value (E : PTm 2) (a w x : PTm n) := inst2 E a (pairT w x)
def rootBit (E : PTm 2) : PTm 2 :=
  inst2 totBody (var 0) (fstT (var 1))*eqb (inst2 E (var 0) (sndT (var 1))) zero

def rootTest (E : PTm 2) : PTm 2 :=
  exB (rootBit E) (fstT (var 1)) (pairT (fstT (var 1)) (pairT (var 0) (sndT (var 1))))

def root (E : PTm 2) (m w x : PTm n) := wit (rootBit E) m (pairT m (pairT w x))

ipra_subst value
ipra_subst root [wit]

theorem bit_at (E : PTm 2) (m w x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (rootBit E) a (pairT m (pairT w x)) ≐
      inst2 totBody a m*eqb (value E a w x) zero := by
  unfold value
  ipra_eval [rootBit,subst_inst2]
  refine congrMul ?_ ?_
  · rw [inst2_tot]
    exact .eqRefl _
  · ipra_rw [congrInst2 E (.eqRefl a) (snd_pair m (pairT w x))]

theorem test_at (E : PTm 2) (m w x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rootTest E) w (pairT m x) ≐
      exB (rootBit E) m (pairT m (pairT w x)) := by
  ipra_eval [rootTest,exB,Foundations.BoundedReflection.allB]

theorem root_yes (E : PTm 2) (m w x a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] inst2 totBody a m ≐ one)
    (zeroAt : Γ ⊢[PRAAx] value E a w x ≐ zero) :
    Γ ⊢[PRAAx] inst2 (rootTest E) w (pairT m x) ≐ one ⋏ le (root E m w x) a := by
  have b := SpreadSingular.nz_of_one ((bit_at E m w x a).eqTrans
    ((congrMul u (eqb_of_eq zeroAt)).eqTrans (Common.mul_one_right _)))
  refine .andI ((test_at _ _ _ _).eqTrans (ex_intro _ b ha)) ?_
  ipra_cases (lt_or_le a (root E m w x)) as [small,ok] with [b]
  · exact .botE _ (b.impE (Foundations.BoundedReflection.ex_least _ small))
  · exact ok

theorem root_spec (E : PTm 2) (m w x : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 (rootTest E) w (pairT m x) ≐ zero)) :
    let a := root E m w x
    Γ ⊢[PRAAx] lt a m ⋏ inst2 totBody a m ≐ one ⋏ value E a w x ≐ zero := by
  intro a
  have ne : Γ ⊢[PRAAx] neg (exB (rootBit E) m (pairT m (pairT w x)) ≐ zero) :=
    .impI (h.wk.impE ((test_at _ _ _ _).eqTrans .hyp0))
  ipra_obtain ⟨ha,b⟩ := SpreadSingular.found _ ne
  have nz : Γ ⊢[PRAAx] neg (inst2 totBody a m*eqb (value E a w x) zero ≐ zero) :=
    .impI (b.wk.impE ((bit_at _ _ _ _ _).eqTrans .hyp0))
  refine .andI ha (.andI ?_ ?_)
  · have u : Γ ⊢[PRAAx] neg (inst2 totBody a m ≐ zero) :=
      .impI (nz.wk.impE ((congrMul .hyp0 (.eqRefl _)).eqTrans (zero_mul _)))
    have cap : Γ ⊢[PRAAx] le (inst2 totBody a m) one := by rw [inst2_tot]; exact eqb_le_one _ _
    exact le_antisymm cap (OrderTactics.one_le_of_ne_zero u)
  · ipra_cases (eq_or_ne (value E a w x) zero) as [z,z] with [nz]
    · exact z
    · exact .botE _ (nz.impE ((congrMul (.eqRefl _) (eqb_of_ne z)).eqTrans (mul_zero _)))

#print axioms root_yes
#print axioms root_spec

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
