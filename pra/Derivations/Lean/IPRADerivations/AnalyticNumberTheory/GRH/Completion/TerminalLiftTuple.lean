import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftProduct

/-! Enumerate ordered tuples of source classes with the original
mixed-radix code. At the terminal index every valid word gives
zero, so the terminal class is specified by the ambient input. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple

open_ipra exports
open LeanProofs.IPRA.Foundations.MixedRadix (Pl Cd prod_succ' pos_of_lt)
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
    Γ ⊢[PRAAx] le (count r x m) (pw S m) := by
  ipra_induct_upto m (le_QF _ _) using [subst_count]
  · exact le_congr (prod_zero r x).eqSymm (pw_zero S).eqSymm (le_refl one)
  · ipra_step [ih,hj] with [h] using [subst_count]
    ipra_scope j sh Δ shifting [x,S]
    ipra_specialize h at j as current with [hj] using [small]
    exact le_congr (prod_succ' r j x').eqSymm (pw_succ S' j).eqSymm (Common.mul_le_mul ih current)

#print axioms valid
#print axioms terminal
#print axioms recover
#print axioms count_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple
