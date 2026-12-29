import IPRADerivations.Foundations.SignedCeilingRow

/-! # Exact deductions from a repeated negative threshold

A threshold of −J and a charge divisible by P give an integral upper
bound on the least row entry. No rounding allowance is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem repeated_negative_credit {L P D : PTm n} (k i E C s J R S : PTm n) {T U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) U)
    (hT : Γ ⊢[PRAAx] ZT.eq T (-ZT.ofNat J)) (hs : Γ ⊢[PRAAx] S ≐ P*s) :
    let X := ZT.ofNat two*(ZT.ofNat (P*L*P*one)*T) - ZT.ofNat two*ZT.ofNat (P*L*i)
    let B := ZT.ofNat L*(ZT.ofNat (one*R)*ZT.ofNat S + ZT.ofNat (one*k*(P*L*k))*U)
    let o := leastRow D (L*P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (o+ZT.ofNat (two*i+R*s+two*P*J)) (ZT.ofNat zero) := by
  intro X B o
  have cap := leastRow_le D (L*P) X B (ZT.ofNat E) (ZT.ofNat C)
    (-ZT.ofNat (two*i+R*s+two*P*J)) hD (Common.one_le_mul _ _ hL hP) (by
      ipra_zle [X,B] 𝔞 (C+D*E) + 𝔞 (D*L*k*(P*L*k))*zsl hU
        with 𝔞 (D*L*R)*natEq hs - 𝔞 (D*two*P*L*P)*ZT.toZ_eq hT)
  ipra_zle [o] zsl cap

#print axioms repeated_negative_credit

end LeanProofs.IPRA.Foundations.SignedFloor
