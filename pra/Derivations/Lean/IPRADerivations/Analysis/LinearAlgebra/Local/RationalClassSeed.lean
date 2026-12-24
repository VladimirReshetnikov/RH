import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealScalarSize

/-! # An occupied row for each active class

The index of a class lattice times the unit lies in that lattice.
Its relative size fits a single cutoff common to all active classes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralAdjugate (weight subst_weight)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

def classSeed {n : ℕ} (E e d D v j : PTm n) :=
  let A := classBasis d D j
  let X := scaleMat (natCode (weight A d)) e d one
  rowIndex E e d D v j (locate E e d D A v X)

ipra_subst classSeed [subst_rowIndex,subst_locate,subst_classBasis,subst_scaleMat,
  subst_natCode,subst_weight]

variable {Γ : List (Fm PTm 1)} {E e d D v j : PTm 1}

theorem class_seed (ord : Γ ⊢[PRAAx] orderData E e d D)
    (on : Γ ⊢[PRAAx] classBit E e d D j ≐ one)
    (wide : Γ ⊢[PRAAx] le (pw (classBound d D) d) v) :
    let l := classSeed E e d D v j
    Γ ⊢[PRAAx] lt l (rowTotal E e d D v v) ⋏ (indexClass E e d D v l ≐ j) := by
  ipra_rcases class_entry ord on as ⟨_,a,cap⟩
  ipra_rcases ideal_scalar_size ord a as ⟨ix,mx,lx,small⟩
  have hit := block_find ord a ix mx lx (le_trans small (le_trans (pw_le_pw d cap) wide))
  have row := (classRow_iff _ _ _ _ _ _ _).iffMpr (.andI on hit.andE₁)
  have h := row_index_at ord row
  exact .andI h.andE₁ h.andE₂.andE₂.andE₁

#print axioms subst_classSeed
#print axioms class_seed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
