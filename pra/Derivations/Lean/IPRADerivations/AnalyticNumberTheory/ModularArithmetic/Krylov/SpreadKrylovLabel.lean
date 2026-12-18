import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPacking

/-! Use an unconstrained block of p^(L+1) digit words for each
label of the original covector. Equal outputs in the same
evaluation fibre recover the full index. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (p L z i : PTm n) :=
  let R := pw p (succ L)
  pairT p (pairT (rem i R) (pairT (quo i R) z))

def label (w A : PTm 2) (p N L z i : PTm n) :=
  word (shiftRow w A digits) p N (state (succ L) z (input p L z i))

def shared (w A v c : PTm 2) (p N L z x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift L)) ⟶
    rowValues A v c (Syn.shift p) (Syn.shift N) (Syn.shift L) (var 0) (Syn.shift z) (succ (Syn.shift L)) ⋏
    rem (dot w v (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift z))) (Syn.shift p) ≐
      rem (dot w v (Syn.shift N) (Syn.shift y) (pairT (var 0) (Syn.shift z))) (Syn.shift p))

def separate (w : PTm 2) (p N L z i j : PTm n) :=
  equalMod w p N (input p L z i) (input p L z j) ⟶
    quo i (pw p (succ L)) ≐ quo j (pw p (succ L))

ipra_subst input
ipra_subst label
ipra_subst shared [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst separate

theorem in_range (p L z i j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (inst2 digits j (input p L z i)) p :=
  lt_congr (digits_at _ _ _ _).eqSymm (.eqRefl _) (Euler.rem_lt hp _)

theorem fixed (w A v c : PTm 2) (p N L z i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shared w A v c p N L z (input p L z i) (input p L z j)) :
    Γ ⊢[PRAAx] fibre w A digits v c p N L z (input p L z i) (input p L z j) := by
  unfold fibre test
  ipra_enter [ht] with [hp] using [subst_input,subst_rowValues,subst_dot]
  have row := h.allOpen.wk.impE ht
  simp only [Syn.shift,subst_input] at row
  exact .andI (in_range _ _ _ _ _ hp) (.andI (in_range _ _ _ _ _ hp) row)

theorem one_to_one (w A v c : PTm 2) (p N L z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one)
    (hz : Γ ⊢[PRAAx] vanishes c L z)
    (h : Γ ⊢[PRAAx] shared w A v c p N L z (input p L z i) (input p L z j))
    (sep : Γ ⊢[PRAAx] separate w p N L z i j)
    (e : Γ ⊢[PRAAx] label w A p N L z i ≐ label w A p N L z j) : Γ ⊢[PRAAx] i ≐ j := by
  have eq := same_word _ _ _ _ _ hp e
  have both := inject _ _ _ _ _ _ _ _ _ _ _ hp hd hz (fixed _ _ _ _ _ _ _ _ _ _ hp h) eq
  have pos := pw_one_le (le_trans Common.one_le_two hp) (succ L)
  have hi := div_mod_at (x := i) (Common.pos_of_one_le pos)
  have hj := div_mod_at (x := j) (Common.pos_of_one_le pos)
  have low := unique _ _ _ _ _ _ hp hi.andE₂ hj.andE₂ both.andE₁
  exact hi.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) (sep.impE both.andE₂)) low).eqTrans
    hj.andE₁.eqSymm)

#print axioms one_to_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
