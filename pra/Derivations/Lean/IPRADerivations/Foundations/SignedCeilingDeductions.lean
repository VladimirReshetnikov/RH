import IPRADerivations.Foundations.SignedCeilingLevel
import IPRADerivations.Foundations.SignedCeilingRowBounds

/-! # Deducting whole units before rounding a signed row

A lower bound of m J on the second input pays J whole units,
independently of the amount already paid by the first input.
The last two inputs also pay an integral part and a rounded part. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem leastRow_deduction {D m : PTm n} (X Y E C : ZT n) (J : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (hY : Γ ⊢[PRAAx] zle (ZT.ofNat (m*J)) Y) :
    Γ ⊢[PRAAx] zle (leastRow D m X Y E C + ZT.ofNat J)
      (leastRow D m X (ZT.ofNat zero) E C) := by
  have paid : Γ ⊢[PRAAx] zle (ZT.ofNat zero + ZT.ofNat m * ZT.ofNat J) Y := by
    ipra_zle zsl hY
  have mono := leastRow_mono hD hm (IntOrder.zle_refl X) paid
    (IntOrder.zle_refl E) (IntOrder.zle_refl C)
  have eq := leastRow_add_multiple_Y D m X (ZT.ofNat zero) E C (ZT.ofNat J) hD hm
  ipra_zle zsl mono with -ZT.toZ_eq eq

theorem scaled_level_deductions {L P D : PTm n} (e r k a b i E C J : PTm n) {T B : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat (L*P*J)) B)
    (hT : Γ ⊢[PRAAx] ZT.eq T (-ZT.ofNat (a*b)))
    (hi : Γ ⊢[PRAAx] i ≐ P*(k*(a*b))) :
    let X := ZT.ofNat two*(ZT.ofNat (e*L*P*r)*T) - ZT.ofNat two*ZT.ofNat (e*L*i)
    let o := leastRow D (L*P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (o+ZT.ofNat (a*(two*e*(r+k)*b)+J)) (ZT.ofNat zero) := by
  intro X o
  have row := leastRow_deduction X B (ZT.ofNat E) (ZT.ofNat C) J hD (Common.one_le_mul _ _ hL hP) hB
  have cap := scaled_level_credit e r k a b i E C hL hP hD (IntOrder.zle_refl _) hT hi
  ipra_zle [o,X] zsl cap + zsl row

theorem leastRow_deductions {D L P : PTm n} (S A B e a b c d : PTm n) {X Y : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] le one L) (hp : Γ ⊢[PRAAx] le one P)
    (bare : Γ ⊢[PRAAx] zle (ZT.ofNat S *
      leastRow D (L*P) X Y (ZT.ofNat zero) (ZT.ofNat zero) + ZT.ofNat A) (ZT.ofNat B)) :
    let o := leastRow D (L*P) X Y (ZT.ofNat (e*L*P*a*b*c)) (ZT.ofNat (e*L*P*d))
    Γ ⊢[PRAAx] zle (ZT.ofNat S*(o + ZT.ofNat (e*a*b*c + quo (e*d) D)) + ZT.ofNat A)
      (ZT.ofNat B) := by
  intro o
  let u := leastRow D (L*P) X Y (ZT.ofNat zero) (ZT.ofNat zero)
  have hm := Common.one_le_mul _ _ hl hp
  have fit := leastRow_fits D (L*P) X Y (ZT.ofNat zero) (ZT.ofNat zero) hd hm
  have floor : Γ ⊢[PRAAx] le (D*quo (e*d) D) (e*d) :=
    Division.mul_quo_le (Common.pos_of_one_le hd)
  have cap := leastRow_le D (L*P) X Y (ZT.ofNat (e*L*P*a*b*c)) (ZT.ofNat (e*L*P*d))
    (u - ZT.ofNat (e*a*b*c + quo (e*d) D)) hd hm (by
      ipra_zle [u] zsl fit + 𝔞 (L*P)*sl floor)
  ipra_zle [o,u] zsl bare + 𝔞 S*zsl cap

#print axioms leastRow_deduction
#print axioms scaled_level_deductions
#print axioms leastRow_deductions

end LeanProofs.IPRA.Foundations.SignedFloor
