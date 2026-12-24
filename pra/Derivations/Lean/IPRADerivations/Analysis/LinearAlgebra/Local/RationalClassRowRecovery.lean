import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowOrder

/-! # Index recovery and the bound from a cumulative row count

The class and word uniquely determine an index, even when sizes tie.
A linear bound on the count through a row's own size gives the strict
index bound used by the multiplication table. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v t z r s i k : PTm n}

theorem index_recover (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (hi : Γ ⊢[PRAAx] indexClass E e d D v r ≐ i)
    (hk : Γ ⊢[PRAAx] indexWord E e d D v r ≐ k) :
    Γ ⊢[PRAAx] rowIndex E e d D v i k ≐ r := by
  have h := (index_entry hr).andE₂.andE₂
  ipra_rw [hi,hk] at h using [subst_rowIndex]
  exact h

theorem index_unique (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (hs : Γ ⊢[PRAAx] lt s (rowTotal E e d D v v))
    (hi : Γ ⊢[PRAAx] indexClass E e d D v r ≐ indexClass E e d D v s)
    (hk : Γ ⊢[PRAAx] indexWord E e d D v r ≐ indexWord E e d D v s) :
    Γ ⊢[PRAAx] r ≐ s :=
  (index_recover hr hi hk).eqSymm.eqTrans (index_entry hs).andE₂.andE₂

theorem index_bound {C : PTm n} (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (cap : Γ ⊢[PRAAx] le (rowTotal E e d D v (indexSize E e d D v r)) (C * indexSize E e d D v r)) :
    Γ ⊢[PRAAx] lt r (C * indexSize E e d D v r) :=
  lt_of_lt_of_le ((index_prefix _ hr).iffMp (le_refl _)) cap

#print axioms index_recover
#print axioms index_unique
#print axioms index_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
