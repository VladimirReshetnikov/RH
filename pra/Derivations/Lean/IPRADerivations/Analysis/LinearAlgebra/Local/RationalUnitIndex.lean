import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowRecovery

/-! # Uniqueness of the occupied index of size one

Every such row lies in the class of the order. Within that class
the unit row has a unique word, and both coordinates recover the rank. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalMatrixAlgebra (identityMat)

variable {Γ : List (Fm PTm 1)} {E e d D v r s : PTm 1}

theorem unit_address (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (size : Γ ⊢[PRAAx] indexSize E e d D v r ≐ one) :
    Γ ⊢[PRAAx] indexClass E e d D v r ≐ classIndex E e d D (identityMat d) := by
  ipra_rcases index_entry hr as ⟨h,eq,_⟩
  exact class_unit_address ord h (eq.eqSymm.eqTrans size)

private theorem transport_unit {i j k : PTm 1}
    (eq : Γ ⊢[PRAAx] i ≐ j)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one)
    (size : Γ ⊢[PRAAx] classSize E e d D v i k ≐ one) :
    Γ ⊢[PRAAx] (classRow E e d D v j k ≐ one) ⋏ (classSize E e d D v j k ≐ one) := by
  ipra_rw [← eq] using [subst_classRow,subst_classSize]
  exact .andI h size

theorem unit_unique (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (hs : Γ ⊢[PRAAx] lt s (rowTotal E e d D v v))
    (sr : Γ ⊢[PRAAx] indexSize E e d D v r ≐ one)
    (ss : Γ ⊢[PRAAx] indexSize E e d D v s ≐ one) :
    Γ ⊢[PRAAx] r ≐ s := by
  have eq := (unit_address ord hr sr).eqTrans (unit_address ord hs ss).eqSymm
  ipra_rcases index_entry hr as ⟨hk,sk,_⟩
  ipra_rcases index_entry hs as ⟨hl,sl,_⟩
  have h := transport_unit eq hk (sk.eqSymm.eqTrans sr)
  exact index_unique hr hs eq (class_unit_word ord h.andE₁ hl h.andE₂ (sl.eqSymm.eqTrans ss))

#print axioms unit_address
#print axioms unit_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
