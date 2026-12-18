import IPRADerivations.Foundations.PowerTactics

/-! # Separating two widths in a product bound

If each of s nonempty blocks has at least one spare entry beyond
c*n, then c*s is strictly below the total space. An extra positive
multiplicity does not change the conclusion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ProductWidths

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a s m c d p : PTm n}

theorem bounds (ha : Γ ⊢[PRAAx] le one a) (hs : Γ ⊢[PRAAx] le one s)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (level : Γ ⊢[PRAAx] le (a*s*(one+m+c*d)) p) :
    Γ ⊢[PRAAx] le d p ⋏ le (c*s) (pred p) := by
  have h : Γ ⊢[PRAAx] le (s*(one+m+c*d)) p := by
    ipra_le sl level + 𝔞 s*(1+𝔞 m+𝔞 c*𝔞 d)*sl ha
  have high : Γ ⊢[PRAAx] le d p := by
    ipra_le sl h + (1+𝔞 m+𝔞 c*𝔞 d)*sl hs + 𝔞 d*sl hc + 1+𝔞 m
  have wide : Γ ⊢[PRAAx] le (succ (c*s)) p := by
    ipra_le sl h + 𝔞 c*𝔞 s*sl hd + sl hs + 𝔞 s*𝔞 m
  have e := Common.pos_of_one_le (le_trans hd high)
  exact .andI high (by ipra_le! with [wide,e])

/-- A squared multiplicity pays for one extra entry per place.
This also covers an empty set of places. -/
theorem square_room {L K : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] le one L)
    (hk : Γ ⊢[PRAAx] le (two*L) K) (level : Γ ⊢[PRAAx] le (K*K*s*(one+m)) p) :
    Γ ⊢[PRAAx] le ((L+one)*s) (pred p) := by
  have twoK : Γ ⊢[PRAAx] le two K := by ipra_le! with [hl,hk]
  have cap : Γ ⊢[PRAAx] le (two*(L+one)) (K*K) := by
    ipra_le! with [Common.mul_le_mul twoK hk,hl]
  have step : Γ ⊢[PRAAx] le (two*((L+one)*s)) p := by
    ipra_le sl level + 𝔞 s*sl cap + 𝔞 K*𝔞 K*𝔞 s*𝔞 m
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le! with [step,hp,Common.pos_of_two_le hp]

#print axioms square_room
#print axioms bounds

end LeanProofs.IPRA.Analysis.ProductWidths
