import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrefixResize

/-! # The first size block has exactly one occupied row

At a positive cutoff the unit occupies rank zero. Every other
occupied rank has size at least two. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D v r : PTm 1}

theorem nonunit_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (ne : Γ ⊢[PRAAx] neg (r ≐ zero)) :
    Γ ⊢[PRAAx] le two (indexSize E e d D v r) := by
  refine Order.lt_of_le_of_ne (index_size_bounds hr).andE₁ ?_
  exact .impI (ne.wk.impE (unit_only ord.wk hr.wk Prf.hyp0.eqSymm))

theorem unit_prefix (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] rowTotal E e d D v one ≐ one := by
  ipra_rcases unit_row ord hv as ⟨h0,size,_⟩
  have low := (index_prefix one h0).iffMp (le_congr size.eqSymm (.eqRefl one) (le_refl one))
  refine le_antisymm ?_ low
  have mono : Γ ⊢[PRAAx] le (rowTotal E e d D v one) (rowTotal E e d D v v) :=
    rowTotal_mono E e d D v hv
  ipra_rcases lt_or_le one (rowTotal E e d D v one) as h | h with [ord,mono]
  · have hr := lt_of_lt_of_le h mono
    have small := (index_prefix one hr).iffMpr h
    exact le_lt_absurd _ small (nonunit_size ord hr (.impI (succ_ne_zero Prf.hyp0)))
  · exact h

#print axioms nonunit_size
#print axioms unit_prefix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
