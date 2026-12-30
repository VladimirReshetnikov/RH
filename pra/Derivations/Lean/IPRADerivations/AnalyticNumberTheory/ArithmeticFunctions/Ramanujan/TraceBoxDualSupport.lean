import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCharacter
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceDualTests

/-! # Quadratic powers and trace duality for all slots

For each slot, require the quadratic power to kill the integral pair
modulo the conductor and both trace pairings to be divisible by it.
This condition on the original integral columns has no lifted root,
box radius, or enumeration index. -/

set_option autoImplicit false
set_option maxHeartbeats 1610000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (dualSupport subst_dualSupport dualSupport_of_check check_of_dualSupport)
open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (readColumn)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lattice (f g : ZB) (L N T P k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    dualSupport traceKernel f g (Syn.shift N) (Syn.shift T) (Syn.shift P) (Syn.shift k)
      (pairT (var 0) (Syn.shift x)))

ipra_subst lattice [subst_dualSupport]

theorem lattice_at (f g : ZB) (L N T P k x j : PTm n)
    (h : Γ ⊢[PRAAx] lattice f g L N T P k x) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] dualSupport traceKernel f g N T P k (pairT j x) := by
  unfold lattice at h
  ipra_elim h at j with [hj] using [subst_dualSupport]

theorem lattice_of_admissible (F f g : ZB) (L N T P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (e : Γ ⊢[PRAAx] layout F f g L N x)
    (h : Γ ⊢[PRAAx] admissible F L N P (root T k) x) :
    Γ ⊢[PRAAx] lattice f g L N T P k x := by
  unfold lattice
  ipra_enter [hj] with [hp,hd,h] using [dvd,pw,rem,subst_ap2,subst_admissible,subst_root]
  have b := e.allImpOpen
  exact dualSupport_of_check traceKernel (readColumn F false) (readColumn F true) f g
    _ _ _ _ _ _ hp hd b.andE₁ b.andE₂ (admissible_at F _ _ _ _ _ _ h hj)

theorem admissible_of_lattice (F f g : ZB) (L N T P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (e : Γ ⊢[PRAAx] layout F f g L N x)
    (h : Γ ⊢[PRAAx] lattice f g L N T P k x) :
    Γ ⊢[PRAAx] admissible F L N P (root T k) x := by
  unfold admissible
  ipra_enter [_hj] with [hp,hd] using [dvd,pw,rem,subst_ap2,subst_root]
  have b := e.allImpOpen
  exact check_of_dualSupport traceKernel (readColumn F false) (readColumn F true) f g
    _ _ _ _ _ _ hp hd b.andE₁ b.andE₂ h.allImpOpen

#print axioms lattice_at
#print axioms lattice_of_admissible
#print axioms admissible_of_lattice

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
