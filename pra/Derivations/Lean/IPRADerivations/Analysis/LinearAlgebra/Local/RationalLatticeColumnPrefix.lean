import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor

/-! # Extending a prefix of column membership tests

The empty prefix requires no tests. Extending a prefix by one
column adds exactly the membership test at the previous bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem columnsIn_zero (A G d : PTm n) : Γ ⊢[PRAAx] columnsIn A G d zero := by
  unfold columnsIn
  ipra_enter [hi]
  exact lt_zero_absurd _ hi

theorem columnsIn_succ (A G d j : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (columnsIn A G d (succ j))
      (columnsIn A G d j ⋏ latticeMem A d (colOfMat G j d)) := by
  refine .iffI ?_ ?_
  · ipra_enter [h]
    refine .andI ?_ (columnsIn_at h (Order.lt_succ_of_le (le_refl j)))
    unfold columnsIn
    ipra_enter [hi] with [h] using [subst_columnsIn,subst_latticeMem,subst_colOfMat]
    exact columnsIn_at h (lt_of_lt_of_le hi (le_succ_self _))
  · ipra_enter [h]
    unfold columnsIn
    ipra_enter [hi] with [h] using [subst_columnsIn,subst_latticeMem,subst_colOfMat]
    ipra_rcases Order.lt_succ_cases hi as earlier | last with [h]
    · exact columnsIn_at h.andE₁ earlier
    · ipra_rw [last] using [subst_latticeMem,subst_colOfMat]
      exact h.andE₂

#print axioms columnsIn_zero
#print axioms columnsIn_succ

end LeanProofs.IPRA.Analysis.RationalCosetCode
