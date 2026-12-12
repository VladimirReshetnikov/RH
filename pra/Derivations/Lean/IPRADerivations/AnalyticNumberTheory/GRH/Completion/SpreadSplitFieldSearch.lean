import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldTest

/-! The polynomial word is computed by a bounded search.
A word witnessing the first-root property need not itself
be the least such word. -/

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

def firstBit (E : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let m := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  eqb (value E a (var 0) x + exB (rootBit E) a (pairT m (pairT (var 0) x))) zero

def search (E : PTm 2) (B m x a : PTm n) :=
  wit (firstBit E) B (pairT a (pairT m x))

ipra_subst search [wit]

theorem first_bit (E : PTm 2) (m x a w : PTm n) :
    Γ ⊢[PRAAx] inst2 (firstBit E) w (pairT a (pairT m x)) ≐
      eqb (value E a w x + exB (rootBit E) a (pairT m (pairT w x))) zero := by
  ipra_eval [firstBit,subst_value,exB,Foundations.BoundedReflection.allB]

theorem search_starts (E : PTm 2) {B m x a w : PTm n}
    (h : Γ ⊢[PRAAx] starts E B m x w a) :
    Γ ⊢[PRAAx] starts E B m x (search E B m x a) a := by
  unfold starts at h
  ipra_rcases h as ⟨hw,z,no⟩
  have yes := (first_bit E m x a w).eqTrans
    (eqb_of_eq ((congrAdd z no).eqTrans (zero_add _)))
  ipra_obtain ⟨lt,nz⟩ := ex_elim _ (ex_intro _ (SpreadSingular.nz_of_one yes) hw)
  have e := (first_bit (Γ := Γ) E m x a (search E B m x a))
  have t := eq_of_eqb_ne (.impI (nz.wk.impE (e.wk.eqTrans .hyp0)))
  exact .andI lt (.andI (Common.add_eq_zero_left t) (Common.add_eq_zero_right t))

def polynomial : PTm 2 :=
  let p := fstT (var 1)
  let d := fstT (sndT (var 1))
  search WordField.evaluation (pw p d) (WordField.size p d) (var 1) (var 0)

theorem polynomial_at (p d H g a : PTm n) :
    Γ ⊢[PRAAx] inst2 polynomial a (WordField.args p d H g) ≐
      search WordField.evaluation (pw p d) (WordField.size p d) (WordField.args p d H g) a := by
  unfold WordField.args
  ipra_eval [polynomial,subst_search,WordField.subst_size]

#print axioms first_bit
#print axioms search_starts
#print axioms polynomial_at

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
