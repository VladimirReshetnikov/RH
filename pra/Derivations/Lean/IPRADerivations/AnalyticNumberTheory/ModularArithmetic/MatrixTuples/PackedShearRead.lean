import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearProduct

/-! # Recognizing a shear by its first column and lower rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t i j A : PTm n}

/-- Read the segment of the first row strictly to the right of the diagonal. -/
def readShear (p N t A : PTm n) := upperPart p one t t (quo A (size p N one))

def unchangedRows (p N A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le one (var 0) ⟶
    row (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift A) (var 0) ≐
      row (Syn.shift p) (Syn.shift N) (Syn.shift N) (unit (Syn.shift p) (Syn.shift N)) (var 0))

ipra_subst readShear [subst_upperPart,subst_size]
ipra_subst unchangedRows [Syn.shift_subst,Syn.subst_shift,subst_row,subst_unit]

theorem readShear_lt (N t A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (readShear p N t A) (size p one t) := upperPart_lt _ _ _ _ hp

theorem shear_above (X : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ one+t)
    (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p N (shear p N t X) i (one+j) ≐ entry p one X i j :=
  (horizontal_right _ _ hp (vertical_lt _ _ _ hp hn) (top_index hn hi)).eqTrans
    (vertical_top _ _ hp hn hi hj)

theorem readShear_at (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ one+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p one (readShear p N t A) i j ≐ entry p N A i (one+j) := by
  have r := horizontal_parts hp hn ha
  refine (upperPart_at hp hn r.andE₂.andE₁ hi hj).eqTrans
    ((horizontal_right _ _ hp r.andE₁ (top_index hn hi)).eqSymm.eqTrans ?_)
  ipra_rw [r.andE₂.andE₂] using [subst_entry]

theorem unchangedRows_at (h : Γ ⊢[PRAAx] unchangedRows p N A)
    (hi : Γ ⊢[PRAAx] lt i N) (k : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] row p N N A i ≐ row p N N (unit p N) i := by
  ipra_elim h at i with [hi,k] using [unchangedRows,subst_row,subst_unit]

theorem shear_readShear (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ one+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (g : Γ ⊢[PRAAx] fixesFirst p N A)
    (r : Γ ⊢[PRAAx] unchangedRows p N A) :
    Γ ⊢[PRAAx] shear p N t (readShear p N t A) ≐ A := by
  have u := le_trans Common.one_le_two hp
  refine ext u (shear_lt _ u hn) ha ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,u,hn,ha,g,r] using
    [subst_shear,subst_entry,subst_readShear,subst_size,subst_fixesFirst,subst_unchangedRows]
  ipra_cases (lt_or_le (var 0) one) as [top,lower] with [hp,u,hn,ha,g,r,hj,hi]
  · ipra_cases (lt_or_le (var 1) one) as [left,right] with [hp,u,hn,ha,g,hj,hi,top]
    · ipra_rw [le_antisymm (Order.le_of_lt_succ left) (zero_le _)] using [subst_entry]
      exact (fixesFirst_at (shear_first _ hp hn) hi).eqTrans (fixesFirst_at g hi).eqSymm
    have j' := offset_lt hn hj right
    ipra_rw [eq_add_of_le right] using [subst_entry]
    exact (shear_above _ u hn top j').eqTrans (readShear_at u hn ha top j')
  exact (shear_below _ hp hn hi hj lower).eqTrans
    (same_row_entry u hi hi hj (unchangedRows_at r hi lower)).eqSymm

#print axioms shear_above
#print axioms shear_readShear

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
