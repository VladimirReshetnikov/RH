import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceHead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # Shears fixing the first coordinate vector -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (coef_zero_word)
open GRH.SpreadSingular (eqb_offset)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t i j X Y A B : PTm n}

def shear (p N t X : PTm n) := triangular p N one t (unit p one) X (unit p t)

def fixesFirst (p N A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift p) (Syn.shift N) (Syn.shift A) (var 0) zero ≐ eqb zero (var 0))

ipra_subst shear [subst_triangular,subst_unit]
ipra_subst fixesFirst [Syn.shift_subst,Syn.subst_shift,subst_entry]

theorem shear_lt (X : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ one+t) :
    Γ ⊢[PRAAx] lt (shear p N t X) (size p N N) := triangular_lt _ _ _ hp hn

theorem shear_injective (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ one+t)
    (hx : Γ ⊢[PRAAx] lt X (size p one t)) (hy : Γ ⊢[PRAAx] lt Y (size p one t))
    (e : Γ ⊢[PRAAx] shear p N t X ≐ shear p N t Y) : Γ ⊢[PRAAx] X ≐ Y := by
  have u := le_trans Common.one_le_two hp
  have f := horizontal_components hp (vertical_lt _ _ _ u hn) (vertical_lt _ _ _ u hn)
    (vertical_lt _ _ _ u hn) (vertical_lt _ _ _ u hn) e
  exact (vertical_components u hx (unit_lt _ u) hy (unit_lt _ u) f.andE₂).andE₁

theorem fixesFirst_at (h : Γ ⊢[PRAAx] fixesFirst p N A) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry p N A i zero ≐ eqb zero i := by
  ipra_elim h at i with [hi] using [fixesFirst,subst_entry]

private theorem shear_zero_below (X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] entry p N (shear p N t X) (one+i) zero ≐ eqb zero (one+i) := by
  refine (horizontal_left _ _ hp (bottom_index hn hi) (le_refl one)).eqTrans
    ((vertical_bottom _ _ hp hn hi (le_refl one)).eqTrans ((coef_zero_word hp _).eqTrans ?_))
  exact (eqb_of_ne (Common.ne_of_lt (le_add_right one i))).eqSymm

theorem shear_first (X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ one+t) :
    Γ ⊢[PRAAx] fixesFirst p N (shear p N t X) := by
  have u := le_trans Common.one_le_two hp
  unfold fixesFirst
  ipra_enter [hi] with [hp,u,hn] using [subst_entry,subst_shear]
  ipra_cases (lt_or_le (var 0) one) as [top,bot] with [hp,u,hn,hi]
  · exact (horizontal_left _ _ u hi (le_refl one)).eqTrans
      ((vertical_top _ _ u hn top (le_refl one)).eqTrans (unit_at hp top (le_refl one)))
  ipra_rw [eq_add_of_le bot] using [subst_entry]
  exact shear_zero_below _ u hn (offset_lt hn hi bot)

theorem shear_below (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (k : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] entry p N (shear p N t X) i j ≐ entry p N (unit p N) i j := by
  have u := le_trans Common.one_le_two hp
  refine Prf.eqTrans ?_ (unit_at hp hi hj).eqSymm
  ipra_cases (lt_or_le j one) as [top,bot] with [hp,u,hn,hi,hj,k]
  · ipra_rw [le_antisymm (Order.le_of_lt_succ top) (zero_le _)] using [subst_entry]
    exact fixesFirst_at (shear_first _ hp hn) hi
  have i' := offset_lt hn hi k
  have j' := offset_lt hn hj bot
  ipra_rw [eq_add_of_le k,eq_add_of_le bot] using [subst_entry]
  exact (horizontal_right _ _ u (vertical_lt _ _ _ u hn) (bottom_index hn i')).eqTrans
    ((vertical_bottom _ _ u hn i' j').eqTrans ((unit_at hp i' j').eqTrans (eqb_offset _ _ _).eqSymm))

#print axioms shear_injective
#print axioms shear_first
#print axioms shear_below

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
