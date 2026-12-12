import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLabels

/-! Base-p digits of a normalized functional at one split place.
The low digits past the last unit are zero. In a primitive lift
the high digit at the pivot is zero, so only i high digits remain
in dimension i+1. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDigits

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shape (v : PTm 2) (p B i j x : PTm n) :=
  le j i ⋏ (inst2 v j x ≐ one) ⋏ Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    lt (inst2 v (var 0) (Syn.shift x)) (Syn.shift B) ⋏
    (lt (Syn.shift j) (var 0) ⟶ rem (inst2 v (var 0) (Syn.shift x)) (Syn.shift p) ≐ zero))

def skip (j t : PTm n) := t+eqb (monus j t) zero

def lowBody (v : PTm 2) : PTm 2 := rem (inst2 v (var 0) (sndT (var 1))) (fstT (var 1))

def highBody (v : PTm 2) : PTm 2 :=
  quo (inst2 v (skip (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))) (fstT (var 1))

def low (v : PTm 2) (p j x : PTm n) := packed (lowBody v) j (pairT p x) p

def high (v : PTm 2) (p i j x : PTm n) :=
  packed (highBody v) i (pairT p (pairT j x)) p

ipra_subst shape [Syn.subst_shift,Syn.shift_subst]
ipra_subst skip
ipra_subst low [Foundations.ConstantRadixPacking.subst_packed]
ipra_subst high [Foundations.ConstantRadixPacking.subst_packed]

theorem entry (v : PTm 2) (p B i j x t : PTm n) (h : Γ ⊢[PRAAx] shape v p B i j x)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] lt (inst2 v t x) B ⋏ (lt j t ⟶ rem (inst2 v t x) p ≐ zero) := by
  have all := h.andE₂.andE₂
  ipra_elim all at t with [ht]

theorem skip_before {j t : PTm n} (h : Γ ⊢[PRAAx] lt t j) :
    Γ ⊢[PRAAx] skip j t ≐ t :=
  (congrAdd (.eqRefl t) (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 h.wk)))).eqTrans (add_zero _)

theorem skip_after {j t : PTm n} (h : Γ ⊢[PRAAx] le j t) :
    Γ ⊢[PRAAx] skip j t ≐ succ t :=
  (congrAdd (.eqRefl t) (eqb_of_eq h)).eqTrans (by ipra_ring)

theorem skip_lt (j : PTm n) {t i : PTm n} (ht : Γ ⊢[PRAAx] lt t i) :
    Γ ⊢[PRAAx] lt (skip j t) (succ i) := by
  unfold skip
  ipra_le sl ht + sl (Common.eqb_le_one (monus j t) zero)

theorem low_at (v : PTm 2) (t p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (lowBody v) t (pairT p x) ≐ rem (inst2 v t x) p := by
  ipra_eval [lowBody]
  exact congrAp2 remF (congrInst2 v (.eqRefl t) (snd_pair p x)) (.eqRefl p)

theorem high_at (v : PTm 2) (t p j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (highBody v) t (pairT p (pairT j x)) ≐ quo (inst2 v (skip j t) x) p := by
  ipra_eval [highBody,subst_skip]
  change Γ ⊢[PRAAx] quo (inst2 v (skip (fstT (sndT (pairT p (pairT j x)))) t)
    (sndT (sndT (pairT p (pairT j x))))) p ≐ quo (inst2 v (skip j t) x) p
  ipra_rw [snd_pair p (pairT j x),fst_pair j x,snd_pair j x] using [subst_skip]

theorem low_digits (v : PTm 2) (p j x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift j) ⟶
      lt (inst2 (lowBody v) (var 0) (Syn.shift (pairT p x))) (Syn.shift p)) := by
  ipra_enter [ht] with [hp]
  ipra_rw [low_at]
  exact (div_mod_at (Common.pos_of_two_le hp)).andE₂

theorem high_digits (v : PTm 2) (p i j x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p (p*p) i j x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      lt (inst2 (highBody v) (var 0) (Syn.shift (pairT p (pairT j x)))) (Syn.shift p)) := by
  ipra_enter [ht] with [hp,h] using [subst_shape]
  ipra_rw [high_at]
  exact Division.quo_lt_of_lt_mul (Common.pos_of_two_le hp)
    (entry v _ _ _ _ _ _ h (skip_lt _ ht)).andE₁

theorem low_lt (v : PTm 2) (p j x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (low v p j x) (pw p j) :=
  packed_lt _ _ _ _ (low_digits v p j x hp)

theorem high_lt (v : PTm 2) (p i j x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p (p*p) i j x) :
    Γ ⊢[PRAAx] lt (high v p i j x) (pw p i) :=
  packed_lt _ _ _ _ (high_digits v p i j x hp h)

theorem low_read (v : PTm 2) (p j x t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt t j) :
    Γ ⊢[PRAAx] rem (quo (low v p j x) (pw p t)) p ≐ rem (inst2 v t x) p :=
  (packed_digit _ _ _ _ _ (low_digits v p j x hp) ht).eqTrans (low_at _ _ _ _)

theorem high_read (v : PTm 2) (p i j x t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p (p*p) i j x) (ht : Γ ⊢[PRAAx] lt t i) :
    Γ ⊢[PRAAx] rem (quo (high v p i j x) (pw p t)) p ≐ quo (inst2 v (skip j t) x) p :=
  (packed_digit _ _ _ _ _ (high_digits v p i j x hp h) ht).eqTrans (high_at _ _ _ _ _)

#print axioms low_read
#print axioms high_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDigits
