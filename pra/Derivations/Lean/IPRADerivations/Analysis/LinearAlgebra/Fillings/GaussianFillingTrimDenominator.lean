import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimInduction

/-! # A branching denominator controlled by the remaining boxes

The multiplier is computed on the two trimmed diagrams. Its bound
depends only on the remaining target heights, since labelling the
variables leaves the column shapes unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction
open SpreadMassFibers (covers)
open TerminalDiagramRadix (diagramDegree subst_diagramDegree)
open TerminalFillingProductAction (fillingValid height subst_height)
open TerminalFillingProductAction (sameColumnShape subst_sameColumnShape)
open TerminalFillingDiagramRows (same_shape_at)
open private originalHeightBody from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadix

variable {n : ℕ} {Γ : List (Fm PTm n)} {D C F d M y p : PTm n} {g : PTm 2}

theorem degree_of_shape (h : Γ ⊢[PRAAx] sameColumnShape D C d) :
    Γ ⊢[PRAAx] diagramDegree D d ≐ diagramDegree C d := by
  refine sum_congr_bounded originalHeightBody originalHeightBody _ _ _ ?_
  ipra_enter [hk] with [h] using [subst_sameColumnShape]
  simpa only [originalHeightBody,inst2,subst_height,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using (same_shape_at _ _ _ _ h hk).andE₂

def trimMultiplier (g : PTm 2) (D F d M y p : PTm n) :=
  fockMultiplier g (trim D d p) (trim F M p) d M y

ipra_subst trimMultiplier [subst_fockMultiplier,subst_trim]

theorem trim_denominator (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches D C d) (r : Γ ⊢[PRAAx] room D C d)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d p) (slack : Γ ⊢[PRAAx] spareRow D d)
    (drop : Γ ⊢[PRAAx] shortDrop D C d p) :
    let t := diagramDegree (trim D d p) d
    let a := trimMultiplier g D F d M y p
    Γ ⊢[PRAAx] le one a ⋏ le a (pw (pw t t) (num 3)) ⋏ clearsSeed g D C F d M y a := by
  have fit := spare_fits slack
  have base := seed_denominator (trim_valid p hd fit) (trim_fits p fit)
    (trim_branches p b cap) (trim_room p r cap) (trim_initial p init) c (trim_assigned p c u)
  refine .andI base.andE₁ (.andI ?_ (restore_rows hd b r init c u cap slack drop base.andE₂.andE₂))
  have eq := degree_of_shape (Γ := Γ) (labelled_shape g (trim D d p) (trim F M p) d M y)
  ipra_rw [← eq]
  exact base.andE₂.andE₁

#print axioms degree_of_shape
#print axioms subst_trimMultiplier
#print axioms trim_denominator

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
