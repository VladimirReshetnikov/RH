import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearTargetAdd

/-! # Reversing a pair of shear parameters

Retain both the label R and the solution Z. Negating both reverses
the move even when different labels have the same target. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q h m t W T R Z Y Y' : PTm n}

def shearMove (q P m t W T h R Z : PTm n) :=
  lt R (size q m t) ⋏ lt Z (size P m t) ⋏
    add P m t (mul P m m t W Z) (shearTarget q P m t W h R) ≐ mul P m t t Z T

ipra_subst shearMove [subst_size,subst_add,subst_mul,subst_shearTarget]

theorem opposite_add (m t Z : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] add P m t (sub P m t zero Z) Z ≐ zero :=
  (add_comm _ _ _ _ hp).eqTrans (add_sub_left Z hp (zero_lt m t hp))

theorem opposite_involutive (hp : Γ ⊢[PRAAx] le one P) (hz : Γ ⊢[PRAAx] lt Z (size P m t)) :
    Γ ⊢[PRAAx] sub P m t zero (sub P m t zero Z) ≐ Z :=
  add_cancel (C := sub P m t zero Z) hp (sub_lt _ _ _ _ hp) hz
    ((opposite_add m t (sub P m t zero Z) hp).eqTrans (add_sub_left Z hp (zero_lt m t hp)).eqSymm)

theorem shearTarget_opposite (W : PTm n) (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hr : Γ ⊢[PRAAx] lt R (size q m t)) :
    Γ ⊢[PRAAx] add P m t (shearTarget q P m t W h (sub q m t zero R))
      (shearTarget q P m t W h R) ≐ zero := by
  have v := le_trans Common.one_le_two hq
  refine (shearTarget_add W hp hq e (sub_lt m t zero R v) hr).eqSymm.eqTrans ?_
  ipra_rw [opposite_add m t R v] using [subst_shearTarget]
  exact shearTarget_zero m t W h (le_trans Common.one_le_two hp) v

theorem affine_reverse (hp : Γ ⊢[PRAAx] le one P)
    (hy : Γ ⊢[PRAAx] add P m t Y' Y ≐ zero)
    (eq : Γ ⊢[PRAAx] add P m t (mul P m m t W Z) Y ≐ mul P m t t Z T) :
    let X := sub P m t zero Z
    Γ ⊢[PRAAx] add P m t (mul P m m t W X) Y' ≐ mul P m t t X T := by
  intro X
  have z := opposite_add m t Z hp
  have a := (mul_add m m t W X Z hp).eqSymm.eqTrans
    ((mul_eq P m m t (.eqRefl W) z).eqTrans (mul_zero _ _ _ _ hp))
  have b := (add_mul m t t X Z T hp).eqSymm.eqTrans
    ((mul_eq P m t t z (.eqRefl T)).eqTrans (zero_mul_matrix _ _ _ _ hp))
  refine add_cancel (C := mul P m t t Z T) hp (add_lt _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  exact ipra_chain [add_eq P m t (.eqRefl _) eq.eqSymm, add_exchange _ _ _ _ _ _ hp,
    add_eq P m t a hy, add_zero hp (zero_lt m t hp), ← b]

theorem shearMove_reverse (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (move : Γ ⊢[PRAAx] shearMove q P m t W T h R Z) :
    let S := sub q m t zero R
    let X := sub P m t zero Z
    Γ ⊢[PRAAx] shearMove q P m t W T h S X ⋏ sub q m t zero S ≐ R ⋏ sub P m t zero X ≐ Z := by
  have u := le_trans Common.one_le_two hp
  have v := le_trans Common.one_le_two hq
  unfold shearMove at move
  ipra_obtain ⟨hr,hz,eq⟩ := move
  have rev := affine_reverse u (shearTarget_opposite W hp hq e hr) eq
  exact .andI (.andI (sub_lt m t zero R v) (.andI (sub_lt m t zero Z u) rev))
    (.andI (opposite_involutive v hr) (opposite_involutive u hz))

#print axioms opposite_add
#print axioms opposite_involutive
#print axioms shearTarget_opposite
#print axioms affine_reverse
#print axioms shearMove_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
