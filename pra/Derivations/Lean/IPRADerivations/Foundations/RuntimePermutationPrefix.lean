import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.RuntimePermutationSums

/-! # Prefix counts under a permutation

For r ≤ k, exactly r positions in the identity and exactly r
in any checked permutation are below r. The partial count keeps
track of both contributions as each position is read. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Foundations.RuntimePermutationPrefix

open_ipra
open MasterCertificate (entry)
open RuntimePermutationSums
  (data subst_data reader reader_at permutation_sum)
open RuntimePermutationWords
  (digit count words horizon permutationBit retained_bound retained_valid checker_reflection)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flag (r i : PTm n) := sg (monus r i)
def mark : PTm 2 := flag (var 1) (var 0)
def first (r j : PTm n) := ap2 (sumF mark) j r
def second (k w r j : PTm n) := ap2 (sumF (reader mark)) j (data k w r)
def cost (k w r j : PTm n) := second k w r j + first r j

ipra_subst flag [sg]
ipra_subst first
ipra_subst second [subst_data]
ipra_subst cost [subst_first,subst_second]

theorem short (r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) : Γ ⊢[PRAAx] flag r i ≐ one :=
  Common.sg_of_one_le (Common.one_le_monus_of_lt i r hi)

theorem long (r i : PTm n) (hi : Γ ⊢[PRAAx] le r i) : Γ ⊢[PRAAx] flag r i ≐ zero :=
  (Common.congrSg hi).eqTrans sg_zero

private theorem mark_at (r i : PTm n) : Γ ⊢[PRAAx] inst2 mark i r ≐ flag r i := by
  simp only [mark,inst2,subst_flag,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem first_succ (r j : PTm n) : Γ ⊢[PRAAx] first r (succ j) ≐ first r j+flag r j :=
  (sum_succ mark j r).eqTrans (congrAdd (.eqRefl _) (mark_at r j))

theorem cost_zero (k w r : PTm n) : Γ ⊢[PRAAx] cost k w r zero ≐ zero :=
  (congrAdd (sum_zero (reader mark) (data k w r)) (sum_zero mark r)).eqTrans (zero_add _)

theorem cost_succ (k w r j : PTm n) :
    Γ ⊢[PRAAx] cost k w r (succ j) ≐ cost k w r j + (flag r (digit k w j)+flag r j) := by
  have e : Γ ⊢[PRAAx] second k w r (succ j) ≐ second k w r j + flag r (digit k w j) :=
    (sum_succ _ _ _).eqTrans (congrAdd (.eqRefl _) ((reader_at _ _ _ _ _).eqTrans (mark_at _ _)))
  refine (congrAdd e (first_succ r j)).eqTrans ?_
  unfold cost
  ipra_ring

theorem within (r t : PTm n) (ht : Γ ⊢[PRAAx] le t r) : Γ ⊢[PRAAx] first r t ≐ t := by
  ipra_induct_upto t (by trivial) using [subst_first]
  · exact sum_zero _ _
  · ipra_step [ih,hi] with [ht] using [subst_first]
    exact (first_succ _ _).eqTrans ((congrAdd ih (short _ _ (le_trans hi ht))).eqTrans (by ipra_ring))

theorem beyond (r j : PTm n) : Γ ⊢[PRAAx] first r (r+j) ≐ r := by
  ipra_induct_upto j (by trivial) using [subst_first]
  · ipra_rw [add_zero r] using [subst_first]
    exact within _ _ (le_refl _)
  · ipra_step [ih,_hi] using [subst_first]
    ipra_scope i sh Δ shifting [r]
    ipra_rw [add_succ r' i] using [subst_first]
    exact (first_succ _ _).eqTrans
      ((congrAdd ih (long _ _ (le_add_right _ _))).eqTrans (add_zero _))

theorem twice_permutation (k w r : PTm n) (hr : Γ ⊢[PRAAx] le r k)
    (hw : Γ ⊢[PRAAx] lt w (horizon k)) (hp : Γ ⊢[PRAAx] permutationBit k w ≐ one) :
    Γ ⊢[PRAAx] cost k w r k ≐ r+r := by
  have a : Γ ⊢[PRAAx] first r k ≐ r := by
    ipra_rw [eq_add_of_le hr] using [subst_first]
    exact beyond _ _
  exact congrAdd ((permutation_sum mark k w r hw hp).eqTrans a) a

theorem twice (k t r : PTm n) (hr : Γ ⊢[PRAAx] le r k) (ht : Γ ⊢[PRAAx] lt t (count k)) :
    Γ ⊢[PRAAx] cost k (entry (words k) t) r k ≐ r+r :=
  twice_permutation _ _ _ hr (retained_bound _ _ ht)
    ((checker_reflection _ _).andE₂.impE (retained_valid _ _ ht))

#print axioms twice

end LeanProofs.IPRA.Foundations.RuntimePermutationPrefix
