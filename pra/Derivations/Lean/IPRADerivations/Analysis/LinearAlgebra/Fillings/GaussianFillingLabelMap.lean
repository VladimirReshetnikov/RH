import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabels

/-! # Relabelling the variables in a filling diagram

The new label matrix is obtained by applying a single map to the
old labels. Different old labels may have the same image. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open TerminalFillingProductAction (dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d ρ k i j : PTm n}

def slotLabel (D k i j : PTm n) := cell (scalarFields (fstT (entry D k)) 0) i j

def labelMapAt (ρ D E k : PTm n) :=
  let m := dimension (entry D k)
  let s := fun (x : PTm n) => Syn.shift (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ Fm.all (lt (var 0) (s m) ⟶
    entry (s ρ) (slotLabel (s E) (s k) (var 1) (var 0)) ≐ slotLabel (s D) (s k) (var 1) (var 0)))

def labelMap (ρ D E d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ labelMapAt (Syn.shift ρ) (Syn.shift D) (Syn.shift E) (var 0))

ipra_subst slotLabel
ipra_subst labelMapAt [subst_slotLabel,subst_dimension,subst_entry]
ipra_subst labelMap [subst_labelMapAt]

theorem labelMap_at (e : Γ ⊢[PRAAx] labelMap ρ D E d) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] entry ρ (slotLabel E k i j) ≐ slotLabel D k i j := by
  have a : Γ ⊢[PRAAx] labelMapAt ρ D E k := by ipra_elim e at k with [hk] using [labelMap,subst_labelMapAt]
  ipra_elim a at i with [hi] using [labelMapAt,Syn.subst_up_shift,subst_dimension,subst_entry,subst_slotLabel]
    at j with [hj] using [subst_slotLabel,subst_entry]

#print axioms subst_slotLabel
#print axioms subst_labelMapAt
#print axioms subst_labelMap
#print axioms labelMap_at

end LeanProofs.IPRA.Analysis.GaussianFillingAction
