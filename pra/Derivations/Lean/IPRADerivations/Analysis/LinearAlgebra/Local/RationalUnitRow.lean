import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitMember
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPaddedSize

/-! # The unit occupies index zero

The constructed unit index witnesses that the table is nonempty.
Monotonicity then forces the first size to equal one. Uniqueness
is asserted only below the occupied count. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalMatrixAlgebra (identityMat)

variable {Γ : List (Fm PTm 1)} {E e d D v r : PTm 1}

theorem unit_row (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] lt zero (rowTotal E e d D v v) ⋏ (indexSize E e d D v zero ≐ one) ⋏
      (indexClass E e d D v zero ≐ classIndex E e d D (identityMat d)) := by
  ipra_rcases unit_index ord hv as ⟨hr,size,_⟩
  have h0 := lt_of_le_of_lt (zero_le _) hr
  have upper := le_congr (padded_active h0) ((padded_active hr).eqTrans size)
    (padded_mono E e d D v (zero_le _))
  have eq := le_antisymm upper (index_size_bounds h0).andE₁
  exact ipra_and [h0,eq,unit_address ord h0 eq]

theorem unit_only (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (size : Γ ⊢[PRAAx] indexSize E e d D v r ≐ one) :
    Γ ⊢[PRAAx] r ≐ zero := by
  ipra_rcases index_size_bounds hr as ⟨lo,hi⟩
  ipra_rcases unit_row ord (le_trans lo hi) as ⟨h0,s0,_⟩
  exact unit_unique ord hr h0 size s0

#print axioms unit_row
#print axioms unit_only

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
