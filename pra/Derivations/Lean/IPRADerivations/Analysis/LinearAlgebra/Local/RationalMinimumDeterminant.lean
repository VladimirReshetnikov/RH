import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Tactic

/-! # Cancelling the score and the adjugate determinant

A short vector gives h m ≤ K v m and v^d ≤ h^(d−1).
When the score m, the determinant h and the dimension d are
positive, cancellation gives the bound h ≤ K^d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {h m d K v : PTm n}

theorem cancel_score (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h)
    (hm : Γ ⊢[PRAAx] le one m) (bound : Γ ⊢[PRAAx] le (h*m) (K*v*m))
    (small : Γ ⊢[PRAAx] le (pw v d) (pw h (pred d))) :
    Γ ⊢[PRAAx] le h (pw K d) := by
  have a := Common.mul_cancel_le hm (le_congr (mul_comm _ _) (mul_comm _ _) bound)
  have b := le_trans (le_congr (.eqRefl _) (pw_mul_bases _ _ _) (pw_le_pw d a))
    (mul_le_mul_left (pw K d) small)
  have e := (congrAp2 powF (Common.pos_of_one_le hd) (.eqRefl h)).eqTrans (pw_succ _ _)
  exact Common.mul_cancel_le (pw_one_le hh (pred d)) (le_congr e (mul_comm _ _) b)

#print axioms cancel_score

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
