import IPRADerivations.Core.Fubini
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.SubstCommand

/-! # Vanishing and transpose laws for rectangular sums of natural numbers -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.RectangularSums

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxSum (B : PTm 3) (N U x : PTm n) := ap2 (sumF (oB B)) N (pairT U x)
ipra_subst boxSum [subst_pairT]

def allCells (B : PTm 3) (N U x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift U)) ⟶
    inst3 B (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero))
ipra_subst allCells [Syn.subst_shift,Syn.shift_subst,subst_inst3]

theorem box_at (B : PTm 3) (N U x i j : PTm n)
    (h : Γ ⊢[PRAAx] boxSum B N U x ≐ zero) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] inst3 B i j x ≐ zero := by
  have row := (oB_at B i U x).eqSymm.eqTrans (sum_zero_elim _ h hi)
  exact (Fubini.row_pt _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ row hj)

theorem box_zero (B : PTm 3) (N U x : PTm n)
    (h : Γ ⊢[PRAAx] allCells B N U x) : Γ ⊢[PRAAx] boxSum B N U x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  refine (oB_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  have row := h.allOpen.wk.impE hi
  have all := row.allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var] at all
  ipra_enter [hj] using [subst_pairT]
  exact (Fubini.row_pt _ _ _ _).eqTrans (all.wk.impE hj)

def transposed (A B : PTm 3) (N U x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
    inst3 A (var 0) (var 1) (Syn.shift (Syn.shift x)) ≐
      inst3 B (var 1) (var 0) (Syn.shift (Syn.shift y))))

ipra_subst transposed [Syn.subst_shift,Syn.shift_subst,subst_inst3]

private theorem transpose_at {A B : PTm 3} {N U x y i j : PTm n}
    (h : Γ ⊢[PRAAx] transposed A B N U x y) (hj : Γ ⊢[PRAAx] lt j U)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst3 A i j x ≐ inst3 B j i y := by
  ipra_elim h at j with [hj] using [transposed,Syn.subst_shift,Syn.shift_subst,subst_inst3]
    at i with [hi] using [subst_inst3,Syn.subst_subst]

/-- After exchanging the two sums, it suffices to compare the transposed entries. -/
theorem box_transpose {A B : PTm 3} {N U x y : PTm n}
    (h : Γ ⊢[PRAAx] transposed A B N U x y) :
    Γ ⊢[PRAAx] boxSum A N U x ≐ boxSum B U N y := by
  refine (fubini A N U x).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj] with [h] using [subst_transposed,subst_pairT]
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h,hj] using [subst_transposed,subst_pairT]
  exact (Fubini.col_pt _ _ _ _).eqTrans
    ((transpose_at h hj hi).eqTrans (Fubini.row_pt _ _ _ _).eqSymm)

#print axioms subst_boxSum
#print axioms subst_allCells
#print axioms box_at
#print axioms box_zero
#print axioms subst_transposed
#print axioms box_transpose

end LeanProofs.IPRA.RectangularSums
