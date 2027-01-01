import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabels

/-! # Taking adjoints commutes with repeating a matrix across a group

The assigned dimensions agree on every slot in a group. Replacing
the diagram labels by independent variables preserves this agreement. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingOccupancy (assigned_at)
open SpreadMassFibers (covers subst_covers)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalFillingDiagramRows (same_shape_at)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y : PTm n} {g : PTm 2}

theorem adjoints_byGroup (A : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] adjoints D (byGroup g A d y) d ≐ byGroup g (adjoints E A M) d y := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,h] using [subst_covers,subst_assignedDimensions,subst_entry,
    subst_adjoints,subst_byGroup]
  ipra_scope k sh Δ shifting [A]
  have hx := assigned_at (assigned_byGroup A' c) hk
  refine (adjoints_at _ _ hk).eqTrans (Prf.eqTrans ?_
    ((byGroup_at g _ _ hk).eqTrans (adjoints_at _ _ hx.andE₁)).eqSymm)
  ipra_rw [hx.andE₂,assigned_dimension_at h hk] using [subst_adjoint]

theorem labelled_dimensions (M : PTm n) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] assignedDimensions g (labelled g D E d M y) E d y := by
  unfold assignedDimensions
  ipra_enter [hk] with [h] using [subst_assignedDimensions,subst_dimension,subst_entry,
    subst_labelled,subst_inst2]
  exact (same_shape_at _ _ _ _ (labelled_shape g _ _ _ _ _) hk).andE₁.eqTrans
    (assigned_dimension_at h hk)

theorem grouped_adjoint (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let r := retainedFillingCount D d
    Γ ⊢[PRAAx] adjoint (operator D (byGroup g A d y) d) r r ≐
      operator D (byGroup g (adjoints E A M) d y) d := by
  intro r
  refine (operator_adjoint _ hd).eqSymm.eqTrans ?_
  ipra_rw [adjoints_byGroup A c h] using [subst_operator]

#print axioms adjoints_byGroup
#print axioms labelled_dimensions
#print axioms grouped_adjoint

end LeanProofs.IPRA.Analysis.GaussianFillingAction
