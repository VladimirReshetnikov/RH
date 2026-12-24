import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWordLimitBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatComparison
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexLinear
import IPRADerivations.Foundations.FilteredRankBound

/-! # A uniform linear bound for the indexed table

Erasing the size coordinate avoids an extra factor of the cutoff.
The remaining box has a fixed number of classes and a word bound
that grows at most linearly with the cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_cap)

def tableFactor {n : ℕ} (e d D : PTm n) := classLimit d D * wordFactor e d D

ipra_subst tableFactor [subst_classLimit,subst_wordFactor]

variable {Γ : List (Fm PTm 1)} {E e d D v t r : PTm 1}

theorem table_count_bound (v : PTm 1) (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] le (rowTotal E e d D v v) (tableFactor e d D * v) := by
  apply count_bound_of_pos
  ipra_enter [hv] with [ord]
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have width := wordLimit_bound e D hd hv
  exact le_congr (rowTotal_flat v ord).eqSymm (mul_assoc _ _ _).eqSymm
    (le_trans (rank_cap flatProgram _ _) (mul_le_mul_left _ width))

theorem prefix_count_bound (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ht : Γ ⊢[PRAAx] le t v) :
    Γ ⊢[PRAAx] le (rowTotal E e d D v t) (tableFactor e d D * t) :=
  le_congr (prefix_count ord ht).eqSymm (.eqRefl _) (table_count_bound t ord)

theorem table_index_bound (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v)) :
    Γ ⊢[PRAAx] lt r (tableFactor e d D * indexSize E e d D v r) :=
  index_bound hr (prefix_count_bound ord (index_size_bounds hr).andE₂)

#print axioms subst_tableFactor
#print axioms table_count_bound
#print axioms prefix_count_bound
#print axioms table_index_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
