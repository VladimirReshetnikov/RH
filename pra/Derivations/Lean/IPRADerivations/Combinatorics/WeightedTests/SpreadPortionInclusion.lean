import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerSplit
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentFixer
import IPRADerivations.Core.LogicTactics

/-! # Inclusion of weighted portions

A pointwise bound on the product of two tests can be summed against
any natural weight. Restricting by a binary fixer preserves a bound
on the other test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {f h g : PTm 2} {N z u v i : PTm n}

def included (f h g : PTm 2) (N z u v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 h (var 0) (Syn.shift u) * inst2 f (var 0) (Syn.shift z))
      (inst2 g (var 0) (Syn.shift v)))

def dominates (h g : PTm 2) (N u v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 h (var 0) (Syn.shift u)) (inst2 g (var 0) (Syn.shift v)))

ipra_subst included [Syn.subst_shift,Syn.shift_subst]
ipra_subst dominates [Syn.subst_shift,Syn.shift_subst]

theorem included_at (inc : Γ ⊢[PRAAx] included f h g N z u v) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst2 h i u * inst2 f i z) (inst2 g i v) := by
  ipra_elim inc at i with [hi] using [included]

theorem dominates_at (dom : Γ ⊢[PRAAx] dominates h g N u v) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst2 h i u) (inst2 g i v) := by
  ipra_elim dom at i with [hi] using [dominates]

theorem dominates_refl (h : PTm 2) (N u : PTm n) :
    Γ ⊢[PRAAx] dominates h h N u u := by
  unfold dominates
  ipra_enter [_hi]
  exact le_refl _

theorem included_fixer (V : PTm 2) (N z : PTm n) (dom : Γ ⊢[PRAAx] dominates h g N u v) :
    Γ ⊢[PRAAx] included (Slots.fixer V) h g N z u v := by
  unfold included
  ipra_enter [hi] with [dom] using [subst_dominates]
  have row := dominates_at dom hi
  ipra_rcases Slots.bit V (var 0) (Syn.shift z) as off | on with [row]
  · ipra_rw [off,mul_zero]
    exact zero_le _
  · ipra_rw [on,Common.mul_one_right]
    exact row

theorem portion_le (W : PTm 2) (x : PTm n) (inc : Γ ⊢[PRAAx] included f h g N z u v) :
    Γ ⊢[PRAAx] le (portion W f h N x z u) (total W g N x v) := by
  unfold portion total
  ipra_sum_lin on N [hi]
  ipra_rw [restrict_at (restrict W f) h,restrict_at W f,restrict_at W g]
  exact le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right _ (inc.allOpen.wk.impE hi))

#print axioms dominates_refl
#print axioms included_fixer
#print axioms portion_le

end LeanProofs.IPRA.Combinatorics.WeightedTests
