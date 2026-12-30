import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianEnergyEntry

/-! # Inverting a signed Gaussian series of finite vectors

The input consists of coordinate names, arithmetic indexing programs
and a sign table. The estimate uses a box at one precision of each
tail vector. The bound B and the witness precisions do not enter the
time program. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianEnergyShell

open_ipra

open GaussianNamedEnergy (scaledF)
open GaussianOrderedTimeShell (rank)
open GaussianSignedShell (data invertible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vectors (f : PR 2) (t m z : PTm 2) (L r x B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ vector f t
    (inst2 m (var 0) (pairT (Syn.shift r) (Syn.shift x)))
    (inst2 z (var 0) (pairT (Syn.shift r) (Syn.shift x)))
    (Syn.shift r) (Syn.shift x) (Syn.shift B))

def row (f : PR 2) (t len m z : PTm 2) (r x B : PTm n) : Fm PTm n :=
  vectors f t m z (inst2 len r x) r x B ⋏
    (le (fstT x) r ⟶ le (inst2 len r x) (pw (succ (two*r)) (rank x)))

def input (f : PR 2) (t len m z : PTm 2) (x B : PTm n) : Fm PTm n :=
  le one B ⋏ (le (threshold (rank x) B) (fstT x) ⋏
    .all (row f t len m z (var 0) (Syn.shift x) (Syn.shift B)))

def nameF (S : PTm 3) (f : PR 2) (t len m z : PTm 2) :=
  GaussianOrderedTimeShell.nameF S (scaledF f t) len (address m z)

ipra_subst vectors [Syn.subst_shift,Syn.shift_subst]
ipra_subst row
ipra_subst input [Syn.subst_shift,Syn.shift_subst]

theorem slots (f : PR 2) (t m z : PTm 2) (L r x B : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (threshold (rank x) B) (fstT x))
    (h : Γ ⊢[PRAAx] vectors f t m z L r x B) :
    Γ ⊢[PRAAx] GaussianOrderedTimeShell.slots (scaledF f t) (address m z) L r x := by
  ipra_enter [hi] with [hb,hr] using [subst_threshold,GaussianOrderedTimeShell.subst_rank,subst_fstT]
  rw [address_at]
  exact slot_of_vector _ _ _ _ _ _ _ hb hr (h.allOpen.wk.impE hi)

theorem ordered_row (f : PR 2) (t len m z : PTm 2) (r x B : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (threshold (rank x) B) (fstT x))
    (h : Γ ⊢[PRAAx] row f t len m z r x B) :
    Γ ⊢[PRAAx] GaussianOrderedTimeShell.row (scaledF f t) len (address m z) r x :=
  .andI (slots _ _ _ _ _ _ _ _ hb hr h.andE₁) h.andE₂

theorem ordered_input (f : PR 2) (t len m z : PTm 2) (x B : PTm n)
    (h : Γ ⊢[PRAAx] input f t len m z x B) :
    Γ ⊢[PRAAx] GaussianOrderedTimeShell.input (scaledF f t) len (address m z) x := by
  have hb := h.andE₁
  have hr := h.andE₂.andE₁
  ipra_enter with [hb,hr] using [subst_threshold,GaussianOrderedTimeShell.subst_rank,subst_fstT]
  exact ordered_row _ _ _ _ _ _ _ _ hb hr h.andE₂.andE₂.allOpen

theorem inverse (S : PTm 3) (f : PR 2) (t len m z : PTm 2) (x B : PTm n)
    (h : Γ ⊢[PRAAx] input f t len m z x B) :
    Γ ⊢[PRAAx] invertible (nameF S f t len m z) (data x) :=
  GaussianOrderedTimeShell.inverse _ _ _ _ _ (ordered_input _ _ _ _ _ _ _ h)

theorem inverse_closed (S : PTm 3) (f : PR 2) (t len m z : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (input f t len m z (var 0) (var 1) ⟶ invertible (nameF S f t len m z) (data (var 0))) :=
  closeUniv 2 (.impI (inverse S f t len m z _ _ Prf.hyp0))

#print axioms slots
#print axioms ordered_row
#print axioms ordered_input
#print axioms inverse
#print axioms inverse_closed

end LeanProofs.IPRA.Analysis.GaussianEnergyShell
