import IPRADerivations.Algebra.QuadraticTileMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicOperatorEntry

/-! # Two-sided action modulo a common modulus

Each entry of the operator is an entry of a product of two regular
blocks. In the source block the input and output slots are reversed.
The local parameters of the two pairs may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (rectMod subst_rectMod tile_rect_mod product_rect_mod slotArgs
   congr_trans congr_of_eq congr_symm qt_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem operator_rect_mod (A B C D : QBody) (T P U V x y p q K : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (left : Γ ⊢[PRAAx] rectMod (target A) (target C) K (U*phi P) (U*phi P)
      (pairT p (frameArgs P U V x)) (pairT q (frameArgs P U V y)))
    (right : Γ ⊢[PRAAx] rectMod (target B) (target D) K (V*phi P) (V*phi P)
      (pairT p (frameArgs P V U x)) (pairT q (frameArgs P V U y))) :
    Γ ⊢[PRAAx] rectMod (operator A B) (operator C D) K (U*V*phi P) (U*V*phi P)
      (pairT p (operatorArgs T P U V x)) (pairT q (operatorArgs T P U V y)) := by
  unfold rectMod
  ipra_enter [hi,hj] with [hp,hk,left,right] using
    [subst_rectMod,subst_pairT,operatorArgs,slotArgs,frameArgs,phi]
  ipra_scope [i,j] sh Δ shifting [T,P,U,V,x,y,p,q]
  have a := ZB.rowMajor_index (U'*V') (phi P') i hi
  have b := ZB.rowMajor_index (U'*V') (phi P') j hj
  have r := ZB.rowMajor_index U' V' _ a.andE₁
  have s := ZB.rowMajor_index U' V' _ b.andE₁
  have u := a.andE₂.andE₂.eqTrans (congrAdd (congrMul r.andE₂.andE₂ (.eqRefl _)) (.eqRefl _))
  have v := b.andE₂.andE₂.eqTrans (congrAdd (congrMul s.andE₂.andE₂ (.eqRefl _)) (.eqRefl _))
  have entry (X Y : QBody) (z t : PTm (n+2)) :=
    qt_trans ((operator X Y).cell_congr (pairT t (operatorArgs T' P' U' V' z)) u v)
      (operator_entry X Y T' P' U' V' z t _ _ _ _ _ _ hp
        r.andE₂.andE₁ a.andE₂.andE₁ s.andE₁ s.andE₂.andE₁ b.andE₂.andE₁)
  exact congr_trans (congr_of_eq hk (entry A B x' p')) (congr_trans
    (product_rect_mod (-ZT.ofNat T') (ZT.ofNat one) hk
      (tile_rect_mod hk left r.andE₁ s.andE₁)
      (tile_rect_mod hk right s.andE₂.andE₁ r.andE₂.andE₁) a.andE₂.andE₁ b.andE₂.andE₁)
    (congr_symm (congr_of_eq hk (entry C D y' q'))))

#print axioms operator_rect_mod

end LeanProofs.IPRA.Analysis.CyclotomicFrame
