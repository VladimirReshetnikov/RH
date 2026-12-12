import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldSearch

/-! The bounded search turns existence of a coefficient
word over the base field for each least unit exponent into
the uniform word program needed by the orbit count. -/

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

def descends (p d H g a : PTm n) :=
  Fm.ex (lt (var 0) (pw (Syn.shift p) (Syn.shift d)) ⋏
    factors (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift g) (var 0) (Syn.shift a))

def descent (p d H g : PTm n) :=
  Fm.all (lt (var 0) (WordField.size (Syn.shift p) (Syn.shift d)) ⟶
    inst2 totBody (var 0) (WordField.size (Syn.shift p) (Syn.shift d)) ≐ one ⟶
    leader (Syn.shift p) (WordField.size (Syn.shift p) (Syn.shift d)) (Syn.shift d) (var 0) ≐ var 0 ⟶
    descends (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift g) (var 0))

ipra_subst descends [Syn.subst_shift,Syn.shift_subst,subst_factors]
ipra_subst descent [Syn.subst_shift,Syn.shift_subst,subst_descends,WordField.subst_size,subst_leader]

variable {p d H g a : PTm n}

theorem initial_of_descent (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (hg : Γ ⊢[PRAAx] WordField.generator p d H g)
    (ha : Γ ⊢[PRAAx] lt a (WordField.size p d))
    (f : Γ ⊢[PRAAx] leader p (WordField.size p d) d a ≐ a)
    (e : Γ ⊢[PRAAx] descends p d H g a) :
    Γ ⊢[PRAAx] starts WordField.evaluation (pw p d) (WordField.size p d) (WordField.args p d H g)
      (inst2 polynomial a (WordField.args p d H g)) a := by
  ipra_rw [polynomial_at] using [subst_starts]
  ipra_obtain w := e with [h,hg,ha,f] using [subst_starts,subst_search,WordField.subst_args,
    WordField.subst_size,WordField.subst_valid,WordField.subst_generator,subst_leader,subst_factors]
  exact search_starts _ (initial_root h hg ha f w.andE₁ w.andE₂)

theorem realizes_of_descent (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (hg : Γ ⊢[PRAAx] WordField.generator p d H g) (e : Γ ⊢[PRAAx] descent p d H g) :
    Γ ⊢[PRAAx] realizes WordField.evaluation polynomial p (WordField.size p d) d (WordField.args p d H g) := by
  unfold realizes
  ipra_enter [ha,u,f] with [h,hg] using [WordField.subst_valid,WordField.subst_generator,
    WordField.subst_args,WordField.subst_size,subst_starts,subst_leader]
  exact initial_of_descent h hg ha f (e.allOpen.wk.wk.wk.impE ha |>.impE u |>.impE f)

#print axioms initial_of_descent
#print axioms realizes_of_descent

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
