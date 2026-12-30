import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianNamedTimeShell
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedShellInverse

/-! # A reciprocal for signed shells with real-valued time names

The program computes the word from the exact sampled amplitudes. A
time program can change its rational outputs at later observations.
Its regularity and common lower bound suffice to keep the same word. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTimeShell

open_ipra

open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedTime (decayF)
open GaussianShellTable (address address_at)
open GaussianShellSeries (regularShells tail)
open GaussianSignedShell (data invertible inverse_of_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (f : PR 2) (len U t J : PTm 2) (r x N : PTm n) : Fm PTm n :=
  sources f U t J (inst2 len r x) (pairT r x) ⋏
    (le (fstT x) r ⟶ (le (inst2 len r x) (pw (succ (two*r)) N) ⋏
      growth J (inst2 len r x) (pairT r x) N r))

def input (f : PR 2) (len U t J : PTm 2) (x N : PTm n) : Fm PTm n :=
  .all (row f len U t J (var 0) (Syn.shift x) (Syn.shift N))

def nameF (B : PTm 3) (f : PR 2) (len U t : PTm 2) :=
  GaussianSignedShell.nameF B len one (decayF f) (GaussianNamedTime.data U t)

ipra_subst row
ipra_subst input [Syn.subst_shift,Syn.shift_subst]

theorem input_at (f : PR 2) (len U t J : PTm 2) (r x N : PTm n)
    (h : Γ ⊢[PRAAx] input f len U t J x N) :
    Γ ⊢[PRAAx] row f len U t J r x N := by
  ipra_elim h at r using [input,subst_row]

theorem regular_shells (B : PTm 3) (f : PR 2) (len U t J : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] input f len U t J x N) :
    Γ ⊢[PRAAx] regularShells (shell B f len U t) (address len) x := by
  refine .allI ?_
  rw [address_at]
  exact shell_regular B f len U t J _ _ _ h.allOpen.andE₁

theorem geometric (B : PTm 3) (f : PR 2) (len U t J : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] input f len U t J x N) :
    Γ ⊢[PRAAx] tail (shell B f len U t) (address len) (fstT x) x := by
  ipra_enter [hr,_hp] with [h] using [subst_fstT]
  rw [address_at]
  have source := input_at f len U t J (var 1) _ _ h
  have limits := source.andE₂.impE hr
  exact shell_bound B f len U t J _ _ _ _ _ source.andE₁ limits.andE₁ limits.andE₂

theorem regular (B : PTm 3) (f : PR 2) (len U t J : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] input f len U t J x N) :
    Γ ⊢[PRAAx] pointCN (nameF B f len U t) (data x) :=
  GaussianFixedTranslation.regular _ _ _
    (GaussianShellSeries.regular _ _ _ _ (regular_shells B f len U t J x N h)
      (geometric B f len U t J x N h))

theorem inverse (B : PTm 3) (f : PR 2) (len U t J : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] input f len U t J x N) :
    Γ ⊢[PRAAx] invertible (nameF B f len U t) (data x) :=
  inverse_of_regular _ _ _ _ _ _ (regular B f len U t J x N h)

theorem inverse_closed (B : PTm 3) (f : PR 2) (len U t J : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (input f len U t J (var 0) (var 1) ⟶
        invertible (nameF B f len U t) (data (var 0))) :=
  closeUniv 2 (.impI (inverse B f len U t J _ _ Prf.hyp0))

#print axioms input_at
#print axioms regular_shells
#print axioms geometric
#print axioms regular
#print axioms inverse
#print axioms inverse_closed

end LeanProofs.IPRA.Analysis.GaussianNamedTimeShell
