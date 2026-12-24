import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowIndex

/-! # The consecutive row sizes are sorted

The rank at the end of the first t size blocks counts precisely the
indices of size at most t. Its use here requires no change of radius. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank rank_lt_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v t z r s i k : PTm n}

theorem index_size_bounds (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v)) :
    Γ ⊢[PRAAx] le one (indexSize E e d D v r) ⋏ le (indexSize E e d D v r) v := by
  have h := GradedBox.bounds (row_select hr).andE₁
  exact .andI h.andE₁ h.andE₂.andE₁

theorem index_size_mono (hrs : Γ ⊢[PRAAx] lt r s)
    (hs : Γ ⊢[PRAAx] lt s (rowTotal E e d D v v)) :
    Γ ⊢[PRAAx] le (indexSize E e d D v r) (indexSize E e d D v s) :=
  GradedBox.grade_mono (GradedBox.stride_pos (row_select hs).andE₁)
    (le_of_lt (FilteredEnumerationCode.selected_increasing rowProgram _ _ r s hrs hs))

theorem index_prefix (t : PTm n) (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v)) :
    Γ ⊢[PRAAx] Fm.iff (le (indexSize E e d D v r) t) (lt r (rowTotal E e d D v t)) := by
  let z := rowSelect E e d D v r
  ipra_rcases row_select hr as ⟨bound,on,eq⟩
  have kept := (row_kept _ _ _ _ _ _).iffMpr on
  refine (GradedBox.grade_le_iff z t (GradedBox.stride_pos bound)).iffTrans (.iffI ?_ ?_)
  · ipra_enter [hz] with [eq,kept]
    exact lt_congr eq (.eqRefl _) (rank_lt_size rowProgram hz kept)
  · ipra_enter [lt] with [eq]
    ipra_rcases lt_or_le z (rawLimit e d D v t) as h | h with [eq,lt]
    · exact h
    · have mono := FilteredEnumeration.rank_mono rowProgram h (rowParams E e d D v)
      exact le_lt_absurd _ (le_congr (.eqRefl _) eq mono) lt

#print axioms index_size_bounds
#print axioms index_size_mono
#print axioms index_prefix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
