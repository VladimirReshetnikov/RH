import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.SubstCommand

/-! # Natural representatives for signed labels modulo a positive period -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_neg zabs_ofNat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace each negative unit by the predecessor of the period. -/
def representative (m : PTm n) (x : ZT n) := x.pos + pred m * x.neg

ipra_subst representative {k} [PTm.subst_pred, ZT.subst]

theorem dvd_representative {m : PTm n} (x : ZT n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd m (zabs (x - ZT.ofNat (representative m x))) := by
  have h : Γ ⊢[PRAAx] ZT.eq (x - ZT.ofNat (representative m x)) (-(ZT.ofNat (m * x.neg))) := by
    change Γ ⊢[PRAAx] x.pos + zero + m * x.neg ≐ zero + (x.neg + (x.pos + pred m * x.neg))
    ipra_lc 𝔞 x.neg * natEq (Common.pos_of_one_le hm)
  exact dvd_of_multiple ((zabs_congr (ZT.toZ_eq h)).eqTrans
    ((zabs_neg _).eqTrans (zabs_ofNat _)))

#print axioms subst_representative
#print axioms dvd_representative

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
