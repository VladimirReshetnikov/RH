import IPRADerivations.Algebra.QuadraticFrameCancellation
import IPRADerivations.Algebra.QuadraticTileIntertwining
import IPRADerivations.Foundations.BlockCoordinates

/-! # Reading a selected coordinate of a diagonal block action

If the first column of D selects offset l, the first column of
block j selects the full address j m + l. The scale on this
coordinate can be replaced by any equal signed term. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.Foundations.BlockCoordinates (address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem diagonal_selector (D : QBody) (e : ZT n) (m z i h j l : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hl : Γ ⊢[PRAAx] lt l m)
    (hd : Γ ⊢[PRAAx] QT.eqFm (D.cell h zero z) (selector (ZT.ofNat one) l h)) :
    Γ ⊢[PRAAx] QT.eqFm (scale e ((diagonal D).cell (i*m+h) (j*m+zero) (diagonalArgs m z)))
      (selector e (i*m+h) (j*m+l)) := by
  have t := diagonal_at D m z i h j zero hh (le_trans (Common.one_le_succ _) hl)
  have d := (eqb_comm (j*m+l) (i*m+h)).eqTrans (address i j m h l hh hl)
  let c := ZT.toZ Γ e
  let δ := ZT.toZ Γ (ZT.ofNat (eqb i j))
  refine .andI ?_ ?_
  · ipra_zlc [scale,selector,c,δ] c * t.andE₁ + c * δ * hd.andE₁ - c * ZT.ofNat_congr d
  · ipra_zlc [scale,selector,c,δ] c * t.andE₂ + c * δ * hd.andE₂

private theorem selector_congr {e f : ZT n} (t j : PTm n) (he : Γ ⊢[PRAAx] ZT.eq e f) :
    Γ ⊢[PRAAx] QT.eqFm (selector e t j) (selector f t j) := by
  refine .andI ?_ (ZT.eq_refl _)
  ipra_zlc [selector] ZT.toZ Γ (ZT.ofNat (eqb j t)) * he

theorem basis_row_scale (R F : QBody) (a b e f : ZT n) (K M N p t y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (he : Γ ⊢[PRAAx] ZT.eq e f)
    (h : Γ ⊢[PRAAx] basisRow R F a b e K M N p t y z) :
    Γ ⊢[PRAAx] basisRow R F a b f K M N p t y z := by
  unfold basisRow
  ipra_enter [_hj] with [hk,he] using [ZT.subst_eq]
  exact congr_trans h.allImpOpen (congr_of_eq hk (selector_congr _ _ he))

theorem basis_column_scale (B D : QBody) (a b e f : ZT n) (K N j t y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (he : Γ ⊢[PRAAx] ZT.eq e f)
    (h : Γ ⊢[PRAAx] basisColumn B D a b e K N j t y z) :
    Γ ⊢[PRAAx] basisColumn B D a b f K N j t y z := by
  unfold basisColumn
  ipra_enter [_hi] with [hk,he] using [ZT.subst_eq]
  exact congr_trans h.allImpOpen (congr_of_eq hk (selector_congr _ _ he))

theorem unit_scale (f : ZT n) : Γ ⊢[PRAAx] ZT.eq ((ZT.ofNat one * ZT.ofNat one) * f) f := by
  ipra_lc

#print axioms diagonal_selector
#print axioms basis_row_scale
#print axioms basis_column_scale
#print axioms unit_scale

end LeanProofs.IPRA.QBody
