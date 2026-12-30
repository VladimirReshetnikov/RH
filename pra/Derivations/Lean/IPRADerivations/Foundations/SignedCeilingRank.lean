import IPRADerivations.Foundations.SignedCeilingRow

/-! # Replicating a signed row at a larger dimension

The positive part is repeated r times. Deductions are made at dimension v
with r ≤ v. The excess in the index and in the two proportional deductions
is taken before rounding, leaving a nonnegative integer saving. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}

def rankSaving (r v e P i j R S A : PTm n) :=
  quo (two*e*monus j (r*i) + monus v r*(R*S + e*P*A)) P

theorem repeated_rank_credit {L P D r v i j : PTm n}
    (k e R S A E E' C C' : PTm n) (T : ZT n) {U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) U)
    (hr : Γ ⊢[PRAAx] le r v) (hi : Γ ⊢[PRAAx] le (r*i) j)
    (hE : Γ ⊢[PRAAx] le (r*E + e*L*P*monus v r*A) E') (hC : Γ ⊢[PRAAx] le (r*C) C') :
    let X := ZT.ofNat two*(ZT.ofNat (e*L*P*one)*T) - ZT.ofNat two*ZT.ofNat (e*L*i)
    let B := ZT.ofNat L*(ZT.ofNat (one*R)*ZT.ofNat S + ZT.ofNat (one*k*(e*L*k))*U)
    let Y := ZT.ofNat two*(ZT.ofNat (e*L*P*r)*T) - ZT.ofNat two*ZT.ofNat (e*L*j)
    let B' := ZT.ofNat L*(ZT.ofNat (v*R)*ZT.ofNat S + ZT.ofNat (v*k*(e*L*k))*U)
    let o := leastRow D (L*P) X B (ZT.ofNat E) (ZT.ofNat C)
    let o' := leastRow D (L*P) Y B' (ZT.ofNat E') (ZT.ofNat C')
    let u := rankSaving r v e P i j R S A
    Γ ⊢[PRAAx] zle (o'+ZT.ofNat u) (ZT.ofNat r*o) := by
  intro X B Y B' o o' u
  have hm := Common.one_le_mul _ _ hL hP
  have fit := leastRow_fits D (L*P) X B (ZT.ofNat E) (ZT.ofNat C) hD hm
  have credit : Γ ⊢[PRAAx] le (P*u) (two*e*monus j (r*i) + monus v r*(R*S + e*P*A)) :=
    Division.mul_quo_le (Common.pos_of_one_le hP)
  have cap := leastRow_le D (L*P) Y B' (ZT.ofNat E') (ZT.ofNat C')
    (ZT.ofNat r*o-ZT.ofNat u) hD hm (by
      ipra_zle [o,X,B,Y,B'] 𝔞 r*zsl fit + 𝔞 (D*L)*sl credit + 𝔞 D*sl hE + sl hC
        + 𝔞 (D*L*monus v r*k*(e*L*k))*zsl hU
        with 𝔞 (D*L*two*e)*natEq (eq_add_of_le hi)
          + 𝔞 (D*L)*(𝔞 (R*S) + 𝔞 (k*(e*L*k))*ZT.toZ Γ U)*natEq (eq_add_of_le hr))
  ipra_zle [o'] zsl cap

#print axioms repeated_rank_credit

end LeanProofs.IPRA.Foundations.SignedFloor
