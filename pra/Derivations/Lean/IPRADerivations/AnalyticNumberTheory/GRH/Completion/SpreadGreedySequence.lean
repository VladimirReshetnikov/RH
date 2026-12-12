import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMomentShare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionShare
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.Pairing

/-!
# A primitive recursive sequence of translates

The first coordinate of `y` is the last translate index. The score
`q(j,(c,y))` is the dimension of the preimage of the span coded by
`c` under translate `j`. The empty code is zero. Each step appends
the least minimizing index. The rank program `R(c,y)` and projected
norm numerator `P(c,y)` read this same code.

The input conditions are only imposed on the resulting initial
segments. They ask for the rank identity, the finite projection and
near-isometry estimates, and the common second moment and dimension
bounds. The output uses the literal greedy sequence in the rank and
spread conditions of `SpreadSelectionCount`.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedySequence

open_ipra
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin subst_argmin)
open SpreadSelectionCount (spreadDecay)
open SpreadSelectionDecay (rankSequence)
open SpreadSelectionShare (spreadShare spread_decay_of_share)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chosen (q : PTm 2) (c y : PTm n) : PTm n :=
  argmin q (fstT y) (pairT c y)

def append (q : PTm 2) (c y : PTm n) : PTm n :=
  succ (pairT c (chosen q c y))

def history (q : PTm 2) (k y : PTm n) : PTm n :=
  ap2 (rec2 zero (append q (var 1) (var 2))) k y

def ranks (q R : PTm 2) : PTm 2 := inst2 R (history q (var 0) (var 1)) (var 1)

ipra_subst chosen [subst_argmin]
ipra_subst append
ipra_subst history

theorem read (q R : PTm 2) (k y : PTm n) :
    inst2 (ranks q R) k y = inst2 R (history q k y) y := by
  change Syn.subst ![k,y] (ranks q R) = _
  simp only [ranks,subst_inst2,subst_history,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem empty (q R : PTm 2) (y : PTm n) (start : Γ ⊢[PRAAx] inst2 R zero y ≐ zero) :
    Γ ⊢[PRAAx] inst2 (ranks q R) zero y ≐ zero := by
  rw [read]
  have h : Γ ⊢[PRAAx] history q zero y ≐ zero := by
    simpa [history] using rec2_zero (Γ := Γ) zero (append q (var 1) (var 2)) y
  exact (congrInst2 R h (.eqRefl _)).eqTrans start

theorem next_rank (q R : PTm 2) (k y : PTm n) :
    Γ ⊢[PRAAx] inst2 (ranks q R) (succ k) y ≐ inst2 R (append q (history q k y) y) y := by
  rw [read]
  apply congrInst2 R _ (.eqRefl _)
  simpa only [history,subst_append,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one, Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    (rec2_succ (Γ := Γ) zero (append q (var 1) (var 2)) k y)

def common (E v d s A H V y : PTm n) : Fm PTm n :=
  le one A ⋏ le one H ⋏ le s d ⋏
  le (num 16*(E+one)*(two*A+num 3)*d) ((num 32*(E+one)+num 3)*A*s) ⋏
  le (v*V) (succ (fstT y)*d*d*A*(A+one)*H*H)

ipra_subst common

def cell (q R P : PTm 2) (E v d s A H V c y : PTm n) : Fm PTm n :=
  let r := inst2 R c y
  let j := chosen q c y
  let Q := inst2 q j (pairT c y)
  let Z := inst2 P c y
  let g := succ (fstT y)
  le Q s ⋏ (inst2 R (append q c y) y+Q ≐ r+s) ⋏
    (lt ((E+one)*r) (E*v) ⟶
      le (A*H*ap2 (sumF q) g (pairT c y)) (Z+g*d*H) ⋏ le (Z*Z) (r*g*V))

def rows (q R P : PTm 2) (K E v d s A H V y : PTm n) : Fm PTm n :=
  .all ((le (var 0) (Syn.shift K) ⟶ le (inst2 (ranks q R) (var 0) (Syn.shift y)) (Syn.shift v)) ⋏
    (lt (var 0) (Syn.shift K) ⟶ cell q R P (Syn.shift E) (Syn.shift v) (Syn.shift d)
      (Syn.shift s) (Syn.shift A) (Syn.shift H) (Syn.shift V)
      (history q (var 0) (Syn.shift y)) (Syn.shift y)))

theorem rise (q R P : PTm 2) (k E v d s A H V y : PTm n)
    (h : Γ ⊢[PRAAx] cell q R P E v d s A H V (history q k y) y) :
    Γ ⊢[PRAAx] le (inst2 (ranks q R) k y) (inst2 (ranks q R) (succ k) y) := by
  unfold cell at h
  ipra_rw [next_rank q R k y]
  rw [read]
  ipra_le sl h.andE₁ with natEq h.andE₂.andE₁

theorem share (q R P : PTm 2) (k E v d s A H V y : PTm n)
    (hc : Γ ⊢[PRAAx] common E v d s A H V y)
    (hr : Γ ⊢[PRAAx] le (inst2 (ranks q R) k y) v)
    (h : Γ ⊢[PRAAx] cell q R P E v d s A H V (history q k y) y)
    (below : Γ ⊢[PRAAx] lt ((E+one)*inst2 (ranks q R) k y) (E*v)) :
    Γ ⊢[PRAAx] le (num 32*(E+one)*v*(inst2 (ranks q R) k y+s))
      (num 32*(E+one)*v*inst2 (ranks q R) (succ k) y+
        (num 16*(E+one)*(v+inst2 (ranks q R) k y)+num 3*v)*s) := by
  unfold common at hc
  ipra_rcases hc as ⟨hA,hH,hs,ratio,moment⟩
  unfold cell at h
  ipra_rw [next_rank q R k y]
  rw [read] at hr below ⊢
  have pair := h.andE₂.andE₂.impE below
  have bound := SpreadMomentShare.least_share q (fstT y) (pairT (history q k y) y)
    v _ d s A (E+one) H _ V hA hH hr hs ratio pair.andE₁ pair.andE₂ moment
  unfold chosen at h
  ipra_le sl bound with 32 * (𝔞 E + 1) * 𝔞 v * natEq h.andE₂.andE₁

theorem sequence (q R P : PTm 2) (K L E v d s A H V y : PTm n)
    (hL : Γ ⊢[PRAAx] le L K)
    (h : Γ ⊢[PRAAx] rows q R P K E v d s A H V y) :
    Γ ⊢[PRAAx] rankSequence (ranks q R) L v y := by
  unfold rankSequence
  ipra_enter with [hL]
  have row := h.allOpen
  refine .andI (.impI (row.andE₁.wk.impE (le_trans Prf.hyp0 hL.wk))) (.impI ?_)
  exact rise q R P _ _ _ _ _ _ _ _ _ (row.andE₂.wk.impE (lt_of_lt_of_le Prf.hyp0 hL.wk))

theorem decay (q R P : PTm 2) (K L E v d s A H V y : PTm n)
    (hL : Γ ⊢[PRAAx] le L K)
    (hc : Γ ⊢[PRAAx] common E v d s A H V y)
    (h : Γ ⊢[PRAAx] rows q R P K E v d s A H V y) :
    Γ ⊢[PRAAx] spreadDecay (ranks q R) L E v s y := by
  apply spread_decay_of_share
  unfold spreadShare
  ipra_enter [hi,below] with [hL,hc] using [subst_common]
  have hk := lt_of_lt_of_le hi hL
  exact share q R P _ _ _ _ _ _ _ _ _ hc (h.allOpen.andE₁.wk2.impE (le_of_lt hk))
    (h.allOpen.andE₂.wk2.impE hk) below

#print axioms sequence
#print axioms decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedySequence
