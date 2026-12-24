import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowOrder
import IPRADerivations.Foundations.IntervalBranch

/-! # Extend a table of sizes by its cutoff

The number of occupied rows can be smaller than the interval reserved
for the sieve. Assigning the cutoff to every unused index preserves
the order of the sizes on the entire interval. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.IntervalBranch (below)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v r s : PTm n}

def paddedSize (E e d D v r : PTm n) :=
  below r (rowTotal E e d D v v) (indexSize E e d D v r) v

ipra_subst paddedSize [Foundations.IntervalBranch.subst_below,subst_rowTotal,subst_indexSize]

theorem padded_active (h : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v)) :
    Γ ⊢[PRAAx] paddedSize E e d D v r ≐ indexSize E e d D v r :=
  Foundations.IntervalBranch.of_lt _ _ h

theorem padded_tail (h : Γ ⊢[PRAAx] le (rowTotal E e d D v v) r) :
    Γ ⊢[PRAAx] paddedSize E e d D v r ≐ v :=
  Foundations.IntervalBranch.of_le _ _ h

theorem padded_le (E e d D v r : PTm n) :
    Γ ⊢[PRAAx] le (paddedSize E e d D v r) v := by
  ipra_rcases lt_or_le r (rowTotal E e d D v v) as h | h
  · exact le_congr (padded_active h).eqSymm (.eqRefl _) (index_size_bounds h).andE₂
  · exact Order.le_of_eq (padded_tail h)

theorem padded_mono (E e d D v : PTm n) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (paddedSize E e d D v r) (paddedSize E e d D v s) := by
  ipra_rcases lt_or_eq_of_le hrs as h | h
  · ipra_rcases lt_or_le s (rowTotal E e d D v v) as hs | hs with [h]
    · exact le_congr (padded_active (Order.lt_trans h hs)).eqSymm (padded_active hs).eqSymm
        (index_size_mono h hs)
    · exact le_congr (.eqRefl _) (padded_tail hs).eqSymm (padded_le _ _ _ _ _ _)
  · ipra_rw [h] using [subst_paddedSize]
    exact le_refl _

#print axioms subst_paddedSize
#print axioms padded_active
#print axioms padded_tail
#print axioms padded_le
#print axioms padded_mono

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
