import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensorGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductorLattice

/-! The measured discriminant on the actual family is the binary–cyclotomic tensor determinant. Its local unit condition follows from the existing size guard. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadNeighborCyclotomic (conductorLattice form subst_form powerBasis subst_powerBasis)
open SpreadNeighborKronecker (tensor_width leading subst_kron)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceFamily.Family (measured_at subst_discriminantOf)
variable {p : PTm n}

variable (Y : Family) (Q : PTm 1) (x : PTm n)

theorem lattice_measure (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x)) :
    Γ ⊢[PRAAx] inst1 (conductorLattice Y Q).measured.discriminant x ≐ traceDisc (inst1 Q x) := by
  rw [measured_at]
  unfold conductorLattice
  ipra_rw [SpreadNeighborKronecker.leading Y (form (powerBasis Q)) x,tensor_width Y (form (powerBasis Q)) x,width] using [subst_discriminantOf,subst_kron]
  simp only [inst1,subst_form,subst_powerBasis]
  exact .eqRefl _

theorem lattice_guard (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (base : Γ ⊢[PRAAx] dvd (num 18480) (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (hp : Γ ⊢[PRAAx] Primes.prime p) (room : Γ ⊢[PRAAx] le (succ (num 4*inst1 Y.places x)) p) :
    Γ ⊢[PRAAx] neg (rem (inst1 (conductorLattice Y Q).measured.discriminant x) p ≐ zero) := by
  ipra_rw [lattice_measure Y Q x width]
  exact tensor_guard hq base hp (le_congr (congrSucc (congrMul (.eqRefl _) width)) (.eqRefl _) room)

theorem lattice_positive (hq : Γ ⊢[PRAAx] le two (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x)) :
    Γ ⊢[PRAAx] le one (inst1 (conductorLattice Y Q).measured.discriminant x) :=
  le_congr (.eqRefl _) (lattice_measure Y Q x width).eqSymm (tensor_disc_positive hq)

#print axioms lattice_positive
#print axioms lattice_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
