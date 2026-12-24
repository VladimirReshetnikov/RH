import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrefixCount

/-! # From a linear count at each cutoff to a bound on indices

It suffices to count the smaller grid at the size of the given row.
In particular a bound valid only for positive sizes suffices. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D v r C : PTm 1}

theorem index_bound_of_count (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (cap : ∀ u : PTm 1, Γ ⊢[PRAAx] le one u ⟶ le u v ⟶
      le (rowTotal E e d D u u) (C * u)) :
    Γ ⊢[PRAAx] lt r (C * indexSize E e d D v r) := by
  ipra_rcases index_size_bounds hr as ⟨lo,hi⟩
  exact index_bound hr (le_congr (prefix_count ord hi).eqSymm (.eqRefl _) (((cap _).impE lo).impE hi))

theorem table_bound_of_count (ord : Γ ⊢[PRAAx] orderData E e d D)
    (cap : ∀ u : PTm 1, Γ ⊢[PRAAx] le one u ⟶ le u v ⟶
      le (rowTotal E e d D u u) (C * u))
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v)) :
    Γ ⊢[PRAAx] lt r (C * v) :=
  lt_of_lt_of_le (index_bound_of_count ord hr cap) (mul_le_mul_left _ (index_size_bounds hr).andE₂)

theorem count_bound_of_pos (E e d D : PTm 1)
    (cap : Γ ⊢[PRAAx] le one v ⟶ le (rowTotal E e d D v v) (C * v)) :
    Γ ⊢[PRAAx] le (rowTotal E e d D v v) (C * v) := by
  ipra_rcases lt_or_le (C * v) (rowTotal E e d D v v) as h | h with [cap]
  · ipra_rcases index_size_bounds h as ⟨lo,hi⟩
    exact cap.impE (le_trans lo hi)
  · exact h

#print axioms count_bound_of_pos
#print axioms index_bound_of_count
#print axioms table_bound_of_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
