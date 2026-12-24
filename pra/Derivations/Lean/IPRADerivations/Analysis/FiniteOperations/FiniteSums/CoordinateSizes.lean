import IPRADerivations.Core.Header
import IPRADerivations.Core.Powers

/-! # Sizes of a box and its family of coordinate lines -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CoordinateLines

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {i d : PTm n}

private theorem split_dimension (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] d ≐ succ (monus d (succ i) + i) :=
  (eq_add_of_le hi).eqTrans ((add_comm _ _).eqTrans (add_succ _ _))

theorem sizes (L : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] pw L d ≐ (pw L (monus d (succ i)) * L) * pw L i :=
  (congrAp2 powF ((split_dimension hi).eqTrans (succ_add _ _).eqSymm) (.eqRefl L)).eqTrans
    ((pw_add _ _ _).eqTrans (congrMul (pw_succ _ _) (.eqRefl _)))

theorem surface (L : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] pw L (pred d) ≐ pw L (monus d (succ i)) * pw L i :=
  (congrAp2 powF ((congrPred (split_dimension hi)).eqTrans (pred_succ _)) (.eqRefl L)).eqTrans
    (pw_add _ _ _)

#print axioms sizes
#print axioms surface

end LeanProofs.IPRA.Analysis.CoordinateLines
