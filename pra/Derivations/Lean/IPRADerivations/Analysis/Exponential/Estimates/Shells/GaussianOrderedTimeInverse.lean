import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianOrderedTimeBudget
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianNamedTimeInverse

/-! # A signed Gaussian reciprocal from real order

The user supplies the time name, its entry addresses, the lengths and
the sign table. For tail shells the order is imposed on the real
value. The program computes both of the natural bounds needed by the
varying-time sampler. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianOrderedTimeShell

open_ipra

open GaussianSignedShell (data invertible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slots (f : PR 2) (t : PTm 2) (m r x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    slot f (inst2 t (var 0) (pairT (Syn.shift r) (Syn.shift x))) (Syn.shift r) (Syn.shift x))

def row (f : PR 2) (len t : PTm 2) (r x : PTm n) : Fm PTm n :=
  slots f t (inst2 len r x) r x ⋏
    (le (fstT x) r ⟶ le (inst2 len r x) (pw (succ (two*r)) (rank x)))

def input (f : PR 2) (len t : PTm 2) (x : PTm n) : Fm PTm n :=
  .all (row f len t (var 0) (Syn.shift x))

def nameF (B : PTm 3) (f : PR 2) (len t : PTm 2) :=
  GaussianNamedTimeShell.nameF B f len (radius f t) t

ipra_subst slots [Syn.subst_shift,Syn.shift_subst]
ipra_subst row
ipra_subst input [Syn.subst_shift,Syn.shift_subst]

theorem sources (f : PR 2) (t : PTm 2) (m r x : PTm n)
    (h : Γ ⊢[PRAAx] slots f t m r x) :
    Γ ⊢[PRAAx] GaussianNamedTimeShell.sources f (radius f t) t floorTerm m (pairT r x) := by
  ipra_enter [hj] using [subst_pairT]
  exact slot_input f t _ _ _ (h.allOpen.wk.impE hj)

theorem growth (m r x : PTm n) (hr : Γ ⊢[PRAAx] le (fstT x) r) :
    Γ ⊢[PRAAx] GaussianNamedTimeShell.growth floorTerm m (pairT r x) (rank x) r := by
  ipra_enter [_hj] with [hr] using [subst_fstT,subst_pairT,subst_rank]
  exact le_congr (.eqRefl _) (large _ _ _ hr).eqSymm (le_refl _)

theorem named_row (f : PR 2) (len t : PTm 2) (r x : PTm n) (h : Γ ⊢[PRAAx] row f len t r x) :
    Γ ⊢[PRAAx] GaussianNamedTimeShell.row f len (radius f t) t floorTerm r x (rank x) :=
  .andI (sources f t _ _ _ h.andE₁)
    (.impI (.andI (h.andE₂.wk.impE Prf.hyp0) (growth _ _ _ Prf.hyp0)))

theorem named_input (f : PR 2) (len t : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] input f len t x) :
    Γ ⊢[PRAAx] GaussianNamedTimeShell.input f len (radius f t) t floorTerm x (rank x) := by
  refine .allI ?_
  simpa only [Syn.shift,subst_rank] using named_row f len t _ _ h.allOpen

theorem inverse (B : PTm 3) (f : PR 2) (len t : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] input f len t x) :
    Γ ⊢[PRAAx] invertible (nameF B f len t) (data x) :=
  GaussianNamedTimeShell.inverse B f len _ t _ x _ (named_input f len t x h)

theorem inverse_closed (B : PTm 3) (f : PR 2) (len t : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (input f len t (var 0) ⟶ invertible (nameF B f len t) (data (var 0))) :=
  closeUniv 1 (.impI (inverse B f len t _ Prf.hyp0))

#print axioms sources
#print axioms growth
#print axioms named_row
#print axioms named_input
#print axioms inverse
#print axioms inverse_closed

end LeanProofs.IPRA.Analysis.GaussianOrderedTimeShell
