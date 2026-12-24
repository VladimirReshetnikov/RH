import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPaddedSize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableBound
import IPRADerivations.Core.OrderTactics

/-! # Bounds for a table with spare positions

Any coefficient above the table factor works. The cutoff can be zero,
in which case the reserved interval is empty. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D v r C : PTm 1}

theorem padded_length (v : PTm 1) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (cap : Γ ⊢[PRAAx] le (tableFactor e d D) C) :
    Γ ⊢[PRAAx] le (rowTotal E e d D v v) (C * v) :=
  le_trans (table_count_bound v ord) (mul_le_mul_right _ cap)

theorem padded_index_bound (ord : Γ ⊢[PRAAx] orderData E e d D)
    (cap : Γ ⊢[PRAAx] le (tableFactor e d D) C)
    (hr : Γ ⊢[PRAAx] lt r (C * v)) :
    Γ ⊢[PRAAx] lt r (C * paddedSize E e d D v r) := by
  ipra_rcases lt_or_le r (rowTotal E e d D v v) as h | h with [ord,cap,hr]
  · ipra_rw [padded_active h]
    exact lt_of_lt_of_le (table_index_bound ord h) (mul_le_mul_right _ cap)
  · ipra_rw [padded_tail h]
    exact hr

theorem padded_bounds (ord : Γ ⊢[PRAAx] orderData E e d D)
    (cap : Γ ⊢[PRAAx] le (tableFactor e d D) C)
    (hr : Γ ⊢[PRAAx] lt r (C * v)) :
    Γ ⊢[PRAAx] le one (paddedSize E e d D v r) ⋏ lt r (C * paddedSize E e d D v r) := by
  have h := padded_index_bound ord cap hr
  exact .andI (OrderTactics.one_le_of_mul_right (lt_of_le_of_lt (zero_le r) h)) h

#print axioms padded_length
#print axioms padded_index_bound
#print axioms padded_bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
