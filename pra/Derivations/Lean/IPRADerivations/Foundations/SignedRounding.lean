import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.BoundedSums

/-! # Integer comparison with a bounded additive error

An error of t in a comparison scaled by t + 1 is too small to
reverse the order of two integers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedRounding

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repetitions (m v : PTm n) := succ (m*v)

def allowance (m v : PTm n) (e : ZT n) : ZT n :=
  ZT.ofNat (repetitions m v)*e + ZT.ofNat v

theorem discrete (A B : ZT n) (t : PTm n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (succ t)*A) (ZT.ofNat (succ t)*B+ZT.ofNat t)) :
    Γ ⊢[PRAAx] zle A B := by
  ipra_cases (lt_or_le (B.pos+A.neg) (A.pos+B.neg)) as [bad,good] with [h]
  · have gap : lt (B.pos+A.neg) (A.pos+B.neg) :: Γ ⊢[PRAAx] zle (B+ZT.ofNat one) A := by
      change _ ⊢[PRAAx] le (B.pos+one+A.neg) (A.pos+(B.neg+zero))
      change _ ⊢[PRAAx] le (succ (B.pos+A.neg)) (A.pos+B.neg) at bad
      ipra_le sl bad
    have contra : lt (B.pos+A.neg) (A.pos+B.neg) :: Γ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat zero) := by
      refine zle_of_comb (zsl h + 𝔞 (succ t)*zsl gap) ?_ (by znn)
      ipra_close
    exact lt_zero_absurd _ (le_congr (add_zero _) (zero_add _) contra)
  · exact good

theorem remove_loss (m S v : PTm n) (x e : ZT n)
    (h : Γ ⊢[PRAAx] zle (-(ZT.ofNat (repetitions m v*S)*x)) (ZT.ofNat m*allowance m v e)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*x)) (ZT.ofNat m*e) := by
  apply discrete _ _ (m*v)
  unfold allowance repetitions at h
  refine zle_of_comb (zsl h) ?_ (by znn)
  ipra_close

#print axioms discrete
#print axioms remove_loss

end LeanProofs.IPRA.Foundations.SignedRounding
