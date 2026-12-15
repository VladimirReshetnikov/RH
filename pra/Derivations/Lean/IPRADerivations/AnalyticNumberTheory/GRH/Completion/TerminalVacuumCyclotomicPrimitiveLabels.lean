import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidues

/-! The cyclotomic labels are the increasing enumeration of the reduced residues. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveLabels

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev labels (P : PTm n) := ReducedResidues.labels P
abbrev label (P i : PTm n) := entry (labels P) i
ipra_subst labels [ReducedResidues.subst_labels]
ipra_subst label [subst_labels,Foundations.MasterCertificate.subst_entry]

theorem count_exact (P : PTm n) : Γ ⊢[PRAAx] length (labels P) ≐ phi P :=
  ReducedResidues.count_exact P

theorem below (P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi P)) : Γ ⊢[PRAAx] lt (label P i) P :=
  ReducedResidues.below P i hi

theorem unit_label (P i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] gcd P (label P i) ≐ one :=
  ReducedResidues.unit_label P i hP hi

theorem increasing (P i j : PTm n) (order : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] lt (label P i) (label P j) :=
  ReducedResidues.increasing P i j order hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveLabels
