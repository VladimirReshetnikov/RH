import IPRADerivations.Foundations.SignedCeilingRow

/-! # A negative threshold with a divisible deduction

If the threshold is −a b and the second deduction is a multiple
of P a b, both contribute whole units after division by L P.
The outer exponent and the two multiplicities are unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_level_credit {L P D : PTm n} (e r k a b i E C : PTm n) {T B : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat zero) B)
    (hT : Γ ⊢[PRAAx] ZT.eq T (-ZT.ofNat (a*b)))
    (hi : Γ ⊢[PRAAx] i ≐ P*(k*(a*b))) :
    let X := ZT.ofNat two*(ZT.ofNat (e*L*P*r)*T) - ZT.ofNat two*ZT.ofNat (e*L*i)
    let o := leastRow D (L*P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (o+ZT.ofNat (a*(two*e*(r+k)*b))) (ZT.ofNat zero) := by
  intro X o
  have cap := leastRow_le D (L*P) X B (ZT.ofNat E) (ZT.ofNat C)
    (-ZT.ofNat (a*(two*e*(r+k)*b))) hD (Common.one_le_mul _ _ hL hP) (by
      ipra_zle [X] 𝔞 (C+D*E) + 𝔞 D*zsl hB
        with 𝔞 (D*two*e*L)*natEq hi - 𝔞 (D*two*e*L*P*r)*ZT.toZ_eq hT)
  ipra_zle [o] zsl cap

#print axioms scaled_level_credit

end LeanProofs.IPRA.Foundations.SignedFloor
