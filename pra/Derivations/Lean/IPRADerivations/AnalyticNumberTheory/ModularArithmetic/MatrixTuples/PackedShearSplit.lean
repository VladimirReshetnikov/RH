import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearParts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularProduct

/-! # Splitting a line shear along an intermediate coordinate subspace -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k l t q X i j : PTm n}

theorem triangular_lower (D A E B T : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (b : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] entry p N (triangular p N k t D A T) i j ≐
      entry p N (triangular p N k t E B T) i j := by
  have i' := offset_lt hn hi b
  ipra_rw [eq_add_of_le b] using [subst_entry]
  ipra_cases (lt_or_le j k) as [left,right] with [hp,hn,i',hj]
  · refine (horizontal_left _ _ hp (bottom_index hn i') left).eqTrans
      (Prf.eqTrans ?_ (horizontal_left _ _ hp (bottom_index hn i') left).eqSymm)
    exact (vertical_bottom _ _ hp hn i' left).eqTrans (vertical_bottom _ _ hp hn i' left).eqSymm
  have j' := offset_lt hn hj right
  ipra_rw [eq_add_of_le right] using [subst_entry]
  refine (horizontal_right _ _ hp (vertical_lt _ _ _ hp hn) (bottom_index hn i')).eqTrans
    (Prf.eqTrans ?_ (horizontal_right _ _ hp (vertical_lt _ _ _ hp hn) (bottom_index hn i')).eqSymm)
  exact (vertical_bottom _ _ hp hn i' j').eqTrans (vertical_bottom _ _ hp hn i' j').eqSymm

theorem shear_split (Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (hq : Γ ⊢[PRAAx] q ≐ l+t)
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) :
    Γ ⊢[PRAAx] shear p N q (horizontal p one l X Y) ≐
      triangular p N k t (shear p k l X) (vertical p one l t Y zero) (unit p t) := by
  have u := le_trans Common.one_le_two hp
  have w := shear_width hn hk hq
  refine ext u (shear_lt _ u w) (triangular_lt _ _ _ u hn) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,u,hn,hk,hq,hx,w] using
    [subst_shear,subst_horizontal,subst_entry,subst_triangular,subst_vertical,subst_unit,subst_size]
  ipra_cases (lt_or_le (var 0) (Syn.shift (Syn.shift k))) as [top,lower] with [hp,u,hn,hk,hq,hx,w,hi,hj]
  · ipra_cases (lt_or_le (var 1) (Syn.shift (Syn.shift k))) as [left,right] with [hp,u,hn,hk,hq,hx,hi,hj,top]
    · exact (shear_restrict _ _ hp hn hk hq top left).eqTrans
        ((horizontal_left _ _ u hi left).eqTrans (vertical_top _ _ u hn top left)).eqSymm
    have j' := offset_lt hn hj right
    ipra_rw [eq_add_of_le right] using [subst_entry]
    exact (shear_tail _ hp hn hk hq hx top j').eqTrans
      ((horizontal_right _ _ u (vertical_lt _ _ _ u hn) hi).eqTrans (vertical_top _ _ u hn top j')).eqSymm
  refine (shear_below _ hp w hi hj (le_trans (le_of_eq_add hk) lower)).eqTrans ?_
  ipra_rw [(triangular_identity hp hn).eqSymm] using [subst_entry]
  exact triangular_lower _ _ _ _ _ u hn hi hj lower

#print axioms triangular_lower
#print axioms shear_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
