import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianEnergyBudget
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianOrderedTimeInverse

/-! # Verifying a shell entry from a vector of coordinates

The dimension and address can vary from entry to entry. A witness
precision only occurs in the proof. Neither the choice of signs nor
the reciprocal program reads it. -/

set_option autoImplicit false
set_option maxHeartbeats 1670000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianEnergyShell

open_ipra

open GaussianNamedEnergy (scaledF scaledData inside scaled_regular scaled_nonnegative)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianOrderedTimeShell (rank slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def escapes (f : PR 2) (t : PTm 2) (m z r B : PTm n) : Fm PTm n :=
  .ex (neg (inside f t (Syn.shift m) (Syn.shift z) (var 0) (Syn.shift r) (Syn.shift B)))

def vector (f : PR 2) (t : PTm 2) (m z r x B : PTm n) : Fm PTm n :=
  regularRows f t m z ⋏ (le (fstT x) r ⟶ escapes f t m z r B)

def address (m z : PTm 2) := scaledData (two*two) m z

ipra_subst escapes [Syn.subst_shift,Syn.shift_subst]
ipra_subst vector

theorem address_at (m z : PTm 2) (i y : PTm n) :
    inst2 (address m z) i y = scaledData (two*two) (inst2 m i y) (inst2 z i y) := by
  simp only [inst2,address,GaussianNamedEnergy.subst_scaledData,two,PTm.subst_mul,
    PTm.subst_succ,PTm.subst_zero]

theorem escapes_at (f : PR 2) (t : PTm 2) (m z r B k : PTm n)
    (h : Γ ⊢[PRAAx] neg (inside f t m z k r B)) :
    Γ ⊢[PRAAx] escapes f t m z r B := by
  ipra_witness k using [escapes,subst_neg,GaussianNamedEnergy.subst_inside]
  exact h

theorem slot_of_vector (f : PR 2) (t : PTm 2) (m z r x B : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (threshold (rank x) B) (fstT x))
    (h : Γ ⊢[PRAAx] vector f t m z r x B) :
    Γ ⊢[PRAAx] slot (scaledF f t) (scaledData (two*two) m z) r x := by
  unfold vector at h
  ipra_rcases h as ⟨reg,escape⟩
  refine .andI (scaled_regular f t _ m z four_pos reg)
    (.andI (scaled_nonnegative _ _ _ _ _ four_pos) ?_)
  ipra_enter [hrx] with [hb,hr,reg,escape]
  have late := le_trans hr hrx
  have hx := escape.impE hrx
  unfold escapes at hx
  ipra_rcases hx as out with [hb,late,reg] using [subst_threshold,GaussianOrderedTimeShell.subst_rank,
    GaussianNamedFiniteProductFamily.subst_regularRows]
  simpa only [Fm.shift,Syn.shift,GaussianNamedPositiveExponentialOrder.subst_realOrder,
    GaussianRationalNaturalScale.subst_naturalPoint,PTm.subst_succ,GaussianShellBudget.subst_rate,
    GaussianOrderedTimeShell.subst_rank,GaussianNamedEnergy.subst_scaledData,PTm.subst_mul,
    two,PTm.subst_zero] using time_order f t _ _ _ _ _ (var 0) hb late reg out

#print axioms address_at
#print axioms escapes_at
#print axioms slot_of_vector

end LeanProofs.IPRA.Analysis.GaussianEnergyShell
