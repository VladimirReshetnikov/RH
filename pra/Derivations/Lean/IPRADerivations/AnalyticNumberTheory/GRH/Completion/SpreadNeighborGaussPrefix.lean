import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussMinor

/-! The ordinary rank gap needs only 2f+7 independent columns.
Probe the initial block and retain the rest in reverse order.
Reversal is its own inverse, so the complement requires no search. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (f : PTm n) := two*f+num 7

def tail (A : System) : PTm 1 := monus A.d (width A.f)

def reverse (A : System) : PTm 2 := monus (inst1 A.d (var 1)) (succ (var 0))

def terminalList (A : System) (V : PTm 2) : Complement := ⟨reverse A,reverse A,V⟩

def probe (A : System) (V : PTm 2) (i x : PTm n) :=
  Fm.all (lt (var 0) (width (inst1 A.f (Syn.shift x))) ⟶
    rem ((terminalList A V).effect A (Syn.shift i) (var 0) (Syn.shift x)) (inst1 A.q (Syn.shift x)) ≐
      rem (eqb (Syn.shift i) (var 0)) (inst1 A.q (Syn.shift x)))

def probes (A : System) (V : PTm 2) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.d (Syn.shift x)) ⟶
    lt (inst2 V (var 0) (Syn.shift x)) (A.size (Syn.shift x)) ⋏
      probe A V (var 0) (Syn.shift x))

ipra_subst width
ipra_subst probe [subst_width,Complement.subst_effect,Syn.subst_shift,Syn.shift_subst]
ipra_subst probes [System.subst_size,subst_probe,Syn.subst_shift,Syn.shift_subst]

theorem tail_at (A : System) (x : PTm n) :
    inst1 (tail A) x = monus (inst1 A.d x) (width (inst1 A.f x)) := by
  simp only [tail,inst1,PTm.subst_monus,subst_width]

theorem reverse_at (A : System) (j x : PTm n) :
    inst2 (reverse A) j x = monus (inst1 A.d x) (succ j) := by
  change Syn.subst ![j,x] (reverse A) = _
  simp only [reverse,PTm.subst_monus,PTm.subst_succ,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem reverse_twice (A : System) (j x : PTm n) (hj : Γ ⊢[PRAAx] lt j (inst1 A.d x)) :
    Γ ⊢[PRAAx] inst2 (reverse A) (inst2 (reverse A) j x) x ≐ j := by
  rw [reverse_at,reverse_at]
  exact Common.monus_of_eq ((eq_add_of_le hj).eqTrans (by ipra_ring))

theorem omitted (A : System) (j x : PTm n) (hj : Γ ⊢[PRAAx] lt j (inst1 A.d x))
    (e : Γ ⊢[PRAAx] le (inst1 (tail A) x) (inst2 (reverse A) j x)) :
    Γ ⊢[PRAAx] lt j (width (inst1 A.f x)) := by
  rw [tail_at,reverse_at] at e
  have h := Common.le_add_monus (Γ := Γ) (inst1 A.d x) (width (inst1 A.f x))
  have u := eq_add_of_le hj
  ipra_le! with [h,u,e]

theorem checked_probe (A : System) (V : PTm 2) (i j x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (width (inst1 A.f x))) (e : Γ ⊢[PRAAx] probe A V i x) :
    Γ ⊢[PRAAx] rem ((terminalList A V).effect A i j x) (inst1 A.q x) ≐
      rem (eqb i j) (inst1 A.q x) := by
  ipra_elim e at j with [hj] using [probe,subst_width,Complement.subst_effect,subst_inst1]

theorem of_probes (A : System) (V : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] probes A V x) :
    Γ ⊢[PRAAx] (terminalList A V).minor A (inst1 (tail A) x) x := by
  unfold Complement.minor
  ipra_enter [hi] using [System.subst_size,Complement.subst_row,subst_inst1]
  have a := h.allOpen.wk.impE hi
  refine .andI a.andE₁ ?_
  have row := a.andE₂
  unfold Syn.shift at row
  unfold Complement.row
  ipra_enter [hj] with [row] using [subst_probe,Complement.subst_column,subst_inst1]
  refine .andI (.impI (reverse_twice A _ _ hj.wk)) (.impI ?_)
  have m := omitted A _ _ hj.wk Prf.hyp0
  exact checked_probe A V _ _ _ m row.wk

#print axioms of_probes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
