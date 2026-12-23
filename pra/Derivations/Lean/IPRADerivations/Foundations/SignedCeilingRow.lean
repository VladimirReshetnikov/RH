import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.SignedFloor

/-! # The least signed entry for a repeated row

The same entry occurs m times. Combine the signed contributions
before dividing by Dm so that only one rounding is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leastRow (D m : PTm n) (X Y E C : ZT n) :=
  zceil (ZT.ofNat D*(X-Y-E)-C) (D*m)

ipra_subst leastRow {k} [subst_zceil]

theorem leastRow_fits (D m : PTm n) (X Y E C : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D*(X-Y-ZT.ofNat m*leastRow D m X Y E C-E)) C := by
  have h := zceil_bounds (ZT.ofNat D*(X-Y-E)-C) (D*m) (Common.one_le_mul _ _ hd hm)
  ipra_zle [leastRow] zsl h.andE₁

theorem leastRow_le (D m : PTm n) (X Y E C a : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat D*(X-Y-ZT.ofNat m*a-E)) C) :
    Γ ⊢[PRAAx] zle (leastRow D m X Y E C) a :=
  zceil_le _ a (D*m) (Common.one_le_mul _ _ hd hm) (by ipra_zle zsl fit)

#print axioms subst_leastRow
#print axioms leastRow_fits
#print axioms leastRow_le

end LeanProofs.IPRA.Foundations.SignedFloor
