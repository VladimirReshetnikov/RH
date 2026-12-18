import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearCompanion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockShear

/-! # Right shear of an invertible companion -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l t m D X Y A B : PTm n}

theorem frameTest_mul (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] lt B (size p m t))
    (a : Γ ⊢[PRAAx] frameTest p k m A ≐ one) (b : Γ ⊢[PRAAx] frameTest p m t B ≐ one) :
    Γ ⊢[PRAAx] frameTest p k t (mul p k m t A B) ≐ one := by
  have u := le_trans Common.one_le_two hp
  have r := (frameInverse_spec a).andE₂
  have s := (frameInverse_spec b).andE₂
  refine frameTest_of (mul_lt t m k (frameInverse p m t B) (frameInverse p k m A) u) ?_
  exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (frame_recovers hp r hb)).eqTrans s)

theorem frameTest_shear (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) : Γ ⊢[PRAAx] frameTest p k k (shear p k l X) ≐ one := by
  have b := blockShear_basis hp hk hx
  exact frameTest_of b.andE₂.andE₁ b.andE₂.andE₂

theorem shear_companion_frame (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) (c : Γ ⊢[PRAAx] companion p k D)
    (d : Γ ⊢[PRAAx] frameTest p k k D ≐ one) :
    Γ ⊢[PRAAx] companion p k (mul p k k k D (shear p k l X)) ⋏
      frameTest p k k (mul p k k k D (shear p k l X)) ≐ one := by
  have u := le_trans Common.one_le_two hp
  refine .andI ?_ (frameTest_mul hp (shear_lt _ u hk) d (frameTest_shear hp hk hx))
  exact sameHead_companion u (by
    unfold sameHead
    ipra_enter [hi] with [hp,hk,c] using [subst_row,subst_mul,subst_shear,subst_companion]
    exact shear_product_row _ hp hk (le_of_lt hi) (companion_zero c hi)) c

theorem shear_fix_top (X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (hy : Γ ⊢[PRAAx] lt Y (size p one t)) :
    Γ ⊢[PRAAx] mul p k k t (shear p k l X) (vertical p one l t Y zero) ≐ vertical p one l t Y zero := by
  have u := le_trans Common.one_le_two hp
  refine (triangular_mul _ _ _ _ _ _ u hk).eqTrans (vertical_eq _ _ _ _ ?_ (mul_zero _ _ _ _ u))
  exact (add_eq _ _ _ (unit_mul hp hy) (mul_zero _ _ _ _ u)).eqTrans (add_zero u hy)

#print axioms frameTest_mul
#print axioms shear_companion_frame
#print axioms shear_fix_top

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
