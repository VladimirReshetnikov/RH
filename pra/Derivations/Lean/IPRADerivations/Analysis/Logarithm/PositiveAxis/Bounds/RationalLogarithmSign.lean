import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmStep

/-! # Recovering rational order from nonpositive logarithmic bounds

If A exceeds B, the reciprocal of A/B is at most B/(B+1).
The single harmonic step gives the latter a strictly negative
upper bound, contradicting a nonpositive bound for A/B. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B D X Y : PTm n} {a b : ZT n}

theorem le_of_under_nonpos (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) (nonpos : Γ ⊢[PRAAx] zle a (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] le A B := by
  have cap : Γ ⊢[PRAAx] under A B (succ B) (ZT.ofNat zero) :=
    under_scaled hd (Common.one_le_succ B) h (by ipra_zle 𝔞 (succ B)*zsl nonpos)
  have inv := under_step h.andE₁.andE₂
  ipra_cases (lt_or_le B A) as [gt,le] with [cap,inv]
  · have bad := under_compare (Common.one_le_succ B) cap inv (mul_le_mul_right B gt)
    ipra_absurd zsl bad
  · exact le

theorem cross_le_of_under_nonpos (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) (inv : Γ ⊢[PRAAx] under Y X D b)
    (nonpos : Γ ⊢[PRAAx] zle (a+b) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] le (A*Y) (X*B) :=
  le_congr (.eqRefl _) (mul_comm _ _) (le_of_under_nonpos hd (product hd h inv) nonpos)

#print axioms le_of_under_nonpos
#print axioms cross_le_of_under_nonpos

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
