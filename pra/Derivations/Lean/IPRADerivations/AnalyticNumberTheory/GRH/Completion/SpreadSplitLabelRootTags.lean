import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRootTest

/-! Enumerate accepted words and read off their least
unit roots. A word vanishing at a and at no earlier unit
contributes a to the list of root tags. -/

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

def count (E : PTm 2) (B m x : PTm n) := size (rootTest E) B (pairT m x)
def tags (E : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  let m := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  root E m (sel (rootTest E) (var 0) B (pairT m x)) x

def includes (E : PTm 2) (B m x a : PTm n) :=
  inst2 (listed (tags E)) a (pairT (count E B m x) (pairT B (pairT m x)))

def starts (E : PTm 2) (B m x w a : PTm n) :=
  lt w B ⋏ value E a w x ≐ zero ⋏ exB (rootBit E) a (pairT m (pairT w x)) ≐ zero

ipra_subst count
ipra_subst includes
ipra_subst starts [exB,Foundations.BoundedReflection.allB]

theorem tags_at (E : PTm 2) (B m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tags E) i (pairT B (pairT m x)) ≐
      root E m (sel (rootTest E) i B (pairT m x)) x := by
  ipra_eval [tags,subst_root,sel,wit]

theorem has_tag (E : PTm 2) (B m x w a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] inst2 totBody a m ≐ one)
    (ok : Γ ⊢[PRAAx] starts E B m x w a) :
    Γ ⊢[PRAAx] includes E B m x a ≐ one := by
  unfold starts at ok
  ipra_rcases ok as ⟨hw,z,no⟩
  ipra_obtain ⟨h,leq⟩ := root_yes E m w x a ha u z
  have ne := SpreadSingular.nz_of_one h
  have t : Γ ⊢[PRAAx] root E m w x ≐ a := by
    refine le_antisymm leq ?_
    have yes := ex_elim _ ((test_at E m w x).eqSymm.eqTrans h)
    ipra_cases (lt_or_le (root E m w x) a) as [bad,g] with [yes,no]
    · exact .botE _ (yes.andE₂.impE (ex_none _ no bad))
    · exact g
  refine hit _ _ _ _ _ (rank_lt_size _ hw ne) ?_
  refine (tags_at _ _ _ _ _).eqTrans ?_
  ipra_rw [sel_rank _ hw ne] using [subst_root]
  exact t

#print axioms tags_at
#print axioms has_tag

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
