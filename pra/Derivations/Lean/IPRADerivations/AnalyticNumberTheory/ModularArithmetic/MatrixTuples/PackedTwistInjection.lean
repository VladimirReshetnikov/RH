import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTwist
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalRow
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse

/-! # The companion twist is injective -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l t D T Z X Y S R i : PTm n}

/-- Form W from a free first row X and a tail S. Translate on the right
by W, and on the left by the negative of W with its first row erased. -/
def lineTwist (p k l t D T Z X S : PTm n) :=
  twist p k t D T Z (vertical p one l t X S) (vertical p one l t zero S)

ipra_subst lineTwist [subst_twist,subst_vertical]

theorem lineTwist_row (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (c : Γ ⊢[PRAAx] companion p k D)
    (e : Γ ⊢[PRAAx] lineTwist p k l t D T Z X S ≐ lineTwist p k l t D T Z Y R)
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] row p k t (vertical p one l t zero S) i ≐ row p k t (vertical p one l t zero R) i := by
  ipra_induct_upto i using [subst_row,subst_vertical]
  · exact (row_vertical_top _ _ _ hp hk (le_refl one)).eqTrans
      (row_vertical_top _ _ _ hp hk (le_refl one)).eqSymm
  ipra_step [ih,hj] with [hp,hk,c,e,hi] using [subst_row,subst_vertical,subst_companion,subst_lineTwist]
  have a := lt_of_le_of_lt hj hi
  have b := twist_row_step hp c e a ih
  refine (row_vertical_succ _ _ _ hp hk a).eqTrans (Prf.eqTrans ?_ (row_vertical_succ _ _ _ hp hk a).eqSymm)
  exact (row_vertical_succ _ _ _ hp hk a).eqSymm.eqTrans (b.eqTrans (row_vertical_succ _ _ _ hp hk a))

theorem lineTwist_injective (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (c : Γ ⊢[PRAAx] companion p k D) (d : Γ ⊢[PRAAx] frameTest p k k D ≐ one)
    (hx : Γ ⊢[PRAAx] lt X (size p one t)) (hy : Γ ⊢[PRAAx] lt Y (size p one t))
    (hs : Γ ⊢[PRAAx] lt S (size p l t)) (hr : Γ ⊢[PRAAx] lt R (size p l t))
    (e : Γ ⊢[PRAAx] lineTwist p k l t D T Z X S ≐ lineTwist p k l t D T Z Y R) :
    Γ ⊢[PRAAx] (X ≐ Y) ⋏ (S ≐ R) := by
  have u := le_trans Common.one_le_two hp
  have w : Γ ⊢[PRAAx] vertical p one l t zero S ≐ vertical p one l t zero R := by
    refine ext_rows u (vertical_lt _ _ _ u hk) (vertical_lt _ _ _ u hk) ?_
    unfold agreeRows
    ipra_enter [hi] with [u,hk,c,e] using [subst_row,subst_vertical,subst_companion,subst_lineTwist]
    exact lineTwist_row u hk c e hi
  have a := (twist_balance k t D T Z (vertical p one l t X S) (vertical p one l t zero S) u).eqTrans
    ((add_eq _ _ _ (mul_eq _ _ _ _ w (.eqRefl _)) e).eqTrans
      (twist_balance k t D T Z (vertical p one l t Y R) (vertical p one l t zero R) u).eqSymm)
  have b := add_cancel u (mul_lt _ _ _ _ _ u) (mul_lt _ _ _ _ _ u) a
  have r := (frameInverse_spec d).andE₂
  refine vertical_components u hx hs hy hr ?_
  exact (frame_recovers hp r (vertical_lt _ _ _ u hk)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) b).eqTrans (frame_recovers hp r (vertical_lt _ _ _ u hk)))

#print axioms lineTwist_row
#print axioms lineTwist_injective

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
