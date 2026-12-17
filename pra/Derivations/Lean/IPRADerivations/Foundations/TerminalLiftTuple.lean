import IPRADerivations.Foundations.MixedRadix
import IPRADerivations.Combinatorics.LegendreDigits
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SelectedProductMargin

/-! # Mixed-radix tuples and adjacent digit pairs

Read a digit and its successor from a bounded code. The digit just
past the end is zero, including for an empty tuple. A uniform bound
on the radices bounds the number of tuples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple

open_ipra exports
open LeanProofs.IPRA.Foundations.MixedRadix (Pl Cd pos_of_lt)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm quo_small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (r : PTm 2) (x k : PTm n) := Pl r k x

def digit (r : PTm 2) (x p j : PTm n) := rem (quo p (count r x j)) (inst2 r j x)

def edge (r : PTm 2) (x p j : PTm n) :=
  pairT j (pairT (digit r x p j) (digit r x p (succ j)))

def small (r : PTm 2) (x m S : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ le (inst2 r (var 0) (Syn.shift x)) (Syn.shift S))

ipra_subst count [Pl]
ipra_subst digit
ipra_subst edge
ipra_subst small [Syn.subst_shift,Syn.shift_subst]

theorem valid (r : PTm 2) (x p j : PTm n) (hr : Γ ⊢[PRAAx] le one (inst2 r j x)) :
    Γ ⊢[PRAAx] lt (digit r x p j) (inst2 r j x) :=
  (dm (Common.pos_of_one_le hr) _).andE₂

theorem terminal (r : PTm 2) (x p m : PTm n)
    (hp : Γ ⊢[PRAAx] lt p (count r x m)) :
    Γ ⊢[PRAAx] digit r x p m ≐ zero := by
  unfold digit
  ipra_rw [quo_small (pos_of_lt hp) hp]
  exact rem_zero _

theorem recover (r d : PTm 2) (x j l : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ j+l)) ⟶
      lt (inst2 d (var 0) (Syn.shift x)) (inst2 r (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] lt (Cd r d (succ j+l) x) (count r x (succ j+l)) ⋏
      digit r x (Cd r d (succ j+l) x) j ≐ inst2 d j x :=
  .andI (Foundations.MixedRadix.code_lt _ _ _ _ h) (Foundations.MixedRadix.decode h)

theorem count_le (r : PTm 2) (x m S : PTm n) (h : Γ ⊢[PRAAx] small r x m S) :
    Γ ⊢[PRAAx] le (count r x m) (pw S m) :=
  prod_le_pow_of_bounded r x m S h

#print axioms valid
#print axioms terminal
#print axioms recover
#print axioms count_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple
