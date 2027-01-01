import IPRADerivations.Combinatorics.OccupancyMajorization
import IPRADerivations.Foundations.ComparisonBits
import IPRADerivations.Core.SumTactics

/-! # Counting the boxes of a diagram by rows

For a collection of columns of height at most N, the occupancies
of the first N rows count every box exactly once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit sg_monus_eq_lt_bit lt_bit_zero_of_le)
open LeanProofs.IPRA.SumTactics (sum_cut_at_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N d j x : PTm n} {h : PTm 2}

theorem initial_lt_bit (h : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (initial h) i j x ≐ ltBit i (inst2 h j x) :=
  (initial_at h i j x).eqTrans (sg_monus_eq_lt_bit _ _)

theorem initial_column (hj : Γ ⊢[PRAAx] le (inst2 h j x) N) :
    Γ ⊢[PRAAx] inst2 (pB (initial h)) j (pairT N x) ≐ inst2 h j x := by
  refine (pB_at _ _ _ _).eqTrans ((sum_cut_at_bounded _ hj ?_).eqTrans
    ((pB_at _ _ _ _).eqSymm.eqTrans (initial_prefix (le_refl _))))
  ipra_enter [_hi] using [subst_inst2]
  exact (Fubini.col_pt _ _ _ _).eqTrans
    ((initial_lt_bit _ _ _ _).eqTrans (lt_bit_zero_of_le (le_add_right _ _)))

theorem initial_total (h : PTm 2) (N d x : PTm n)
    (bounds : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      le (inst2 h (var 0) (Syn.shift x)) (Syn.shift N))) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (initial h))) N (pairT d x) ≐ ap2 (sumF h) d x := by
  refine (fubini _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj]
  exact initial_column (bounds.allOpen.wk.impE hj)

#print axioms initial_lt_bit
#print axioms initial_column
#print axioms initial_total

end LeanProofs.IPRA.Combinatorics.Occupancy
