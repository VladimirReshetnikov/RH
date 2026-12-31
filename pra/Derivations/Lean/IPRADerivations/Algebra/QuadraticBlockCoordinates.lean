import IPRADerivations.Algebra.QuadraticBlockUnit
import IPRADerivations.Foundations.BlockCoordinates

/-! # A quadratic matrix unit selected by a single block number

The input index u already records a matrix position. Its row and
column need no separate bounds to compare it with the cell (i,j). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.Foundations.BlockCoordinates (address coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_coordinates (D : QBody) (V R x p u k i h j l : PTm n)
    (hj : Γ ⊢[PRAAx] lt j V) (hk : Γ ⊢[PRAAx] lt k R)
    (hh : Γ ⊢[PRAAx] lt h R) (hl : Γ ⊢[PRAAx] lt l R) :
    Γ ⊢[PRAAx] QT.eqFm ((blockUnit D).cell (i*R+h) (j*R+l)
      (pairT p (pairT (u*R+k) (blockUnitArgs V R x))))
      (scale (ZT.ofNat (eqb u (i*V+j))) (D.cell h l (pairT k x))) := by
  have hv := le_trans (Common.one_le_succ j) hj
  have eq := coordinate u V hv
  have hr := (div_mod_at (x := u) (Common.pos_of_one_le hv)).andE₂
  have δ := (eqb_comm u (i*V+j)).eqTrans ((Common.congrEqb (.eqRefl _) eq).eqTrans
    (address i (quo u V) V j (rem u V) hj hr))
  have t := congrAdd (congrMul eq (.eqRefl R)) (.eqRefl k)
  have a := congrPairT (.eqRefl (i*R+h)) (congrPairT (.eqRefl p)
    (congrPairT t (.eqRefl (blockUnitArgs V R x))))
  have b := block_unit_at D V R x p (quo u V) (rem u V) k i h j l hr hk hh hl
  refine .andI ?_ ?_ <;> apply ZT.derive
  · simp only [scale,cell,val,ZT.toZ_mul,ZT.toZ_eq (ZT.ofNat_congr δ),
      ZB.toZ_val_congr (blockUnit D).re (.eqRefl (j*R+l)) a]
    exact (ZT.toZ_eq b.andE₁).trans (ZT.toZ_mul _ _)
  · simp only [scale,cell,val,ZT.toZ_mul,ZT.toZ_eq (ZT.ofNat_congr δ),
      ZB.toZ_val_congr (blockUnit D).im (.eqRefl (j*R+l)) a]
    exact (ZT.toZ_eq b.andE₂).trans (ZT.toZ_mul _ _)

#print axioms block_coordinates

end LeanProofs.IPRA.QBody
