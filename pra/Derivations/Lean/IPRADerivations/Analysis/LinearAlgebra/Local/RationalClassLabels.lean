import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImage

/-! # Every image label decodes to an active class

The seed row for a class and any other row representing that class
give identical tags. Their indices in the image therefore agree. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses

variable {Γ : List (Fm PTm 1)} {b : ClassImage} {a u l j : PTm 1}

theorem label_row (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) (hl : Γ ⊢[PRAAx] lt l b.rows) :
    Γ ⊢[PRAAx] b.label (b.address l) ≐ index b.key b.rows (var 0) l := by
  ipra_rcases seed_spec ord (active hl) as ⟨hs,eq⟩
  refine (joint_index_iff (b.column b.F) (b.column b.G) (var 0) hs hl).iffMpr ?_
  simp only [column_at]
  ipra_rw [eq] using [subst_inst2]
  exact .andI (.eqRefl _) (.eqRefl _)

theorem label_lt (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D)
    (on : Γ ⊢[PRAAx] classBit b.E b.e b.d b.D a ≐ one) :
    Γ ⊢[PRAAx] lt (b.label a) b.card :=
  (index_spec (joint_laws _ _ _ _) (seed_spec ord on).andE₁).andE₂

theorem decode_spec (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) (hj : Γ ⊢[PRAAx] lt j b.card) :
    Γ ⊢[PRAAx] (classBit b.E b.e b.d b.D (b.decode j) ≐ one) ⋏ (b.label (b.decode j) ≐ j) := by
  ipra_rcases rep_spec hj as ⟨hl,eq⟩
  exact .andI (active hl) ((label_row ord hl).eqTrans eq)

theorem label_zero (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) :
    Γ ⊢[PRAAx] b.label (b.address zero) ≐ zero :=
  (label_row ord (rows_pos ord)).eqTrans (index_zero (joint_laws _ _ _ _) (rows_pos ord))

#print axioms label_row
#print axioms label_lt
#print axioms decode_spec
#print axioms label_zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
