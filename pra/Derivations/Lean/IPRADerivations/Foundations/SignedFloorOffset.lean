import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.SignedFloor

/-! # Division of a scaled integer after subtracting a fixed charge

When the same positive integer scales the initial dividend and divides
the final balance, a single ceiling gives the exact adjustment to the
initial dividend. The charge and the dividend can have either sign. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d k : PTm n}

/-- Eliminate the outer floor division without assuming divisibility. -/
theorem scaled_offset (x b : ZT n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] ZT.eq (zfloor (zfloor (ZT.ofNat k * x) d - b) k)
      (zfloor (x - zceil (ZT.ofNat d * b) k) d) := by
  let c := zceil (ZT.ofNat d * b) k
  let q := zfloor (x - c) d
  have u := zceil_bounds (ZT.ofNat d * b) k hk
  have v := zfloor_bounds (x - c) d hd
  have lo := le_zfloor (ZT.ofNat k * q + b) (ZT.ofNat k * x) d hd
    (by ipra_zle 𝔞 k * zsl v.andE₁ + zsl u.andE₁)
  have hi := zfloor_le_of_lt_succ (ZT.ofNat k * x)
    (ZT.ofNat k * (q + ZT.ofNat one) + b - ZT.ofNat one) d hd
    (by ipra_zle 𝔞 k * zsl v.andE₂ + zsl u.andE₂)
  exact le_antisymm (zfloor_le_of_lt_succ _ _ k hk (by ipra_zle zsl hi))
    (le_zfloor _ _ k hk (by ipra_zle zsl lo))

/-- One unit in the dividend per copy pays a single unit after
division, even when the unscaled quotient is negative. -/
theorem scaled_reserve (x : ZT n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] zle (ZT.ofNat k * (zfloor x d - ZT.ofNat one) + ZT.ofNat one)
      (zfloor (ZT.ofNat k * x) d) := by
  apply le_zfloor _ _ _ hd
  ipra_zle 𝔞 k * zsl (zfloor_bounds x d hd).andE₁ + 𝔞 d * sl hk

/-- For a unit charge the loss from splitting the budget is at most one. -/
theorem unit_offset_bounds (x : ZT n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) :
    let y := zfloor (zfloor (ZT.ofNat k * x) d - ZT.ofNat one) k
    Γ ⊢[PRAAx] zle (zfloor x d - ZT.ofNat one) y ⋏ zle y (zfloor x d) := by
  intro y
  have upper := zfloor_le_of_lt_succ (ZT.ofNat k * x)
    (ZT.ofNat k * (zfloor x d + ZT.ofNat one) - ZT.ofNat one) d hd
    (by ipra_zle 𝔞 k * zsl (zfloor_bounds x d hd).andE₂ + sl hk)
  exact .andI (le_zfloor _ _ _ hk (by ipra_zle zsl (scaled_reserve x hd hk)))
    (zfloor_le_of_lt_succ _ _ _ hk (by ipra_zle zsl upper + 1))

/-- A floor taken after scaling twice maximizes the payment for the product of the scales. -/
theorem scaled_maximum (K k d : PTm n) (v : ZT n) (hd : Γ ⊢[PRAAx] le one d) :
    let A := zfloor (ZT.ofNat k * (ZT.ofNat K * v)) d
    (Γ ⊢[PRAAx] zle (ZT.ofNat d * A) (ZT.ofNat (K*k) * v)) ∧
    ∀ a, (Γ ⊢[PRAAx] zle (ZT.ofNat d * a) (ZT.ofNat (K*k) * v)) → (Γ ⊢[PRAAx] zle a A) := by
  intro A
  have low := (zfloor_bounds (ZT.ofNat k * (ZT.ofNat K * v)) d hd).andE₁
  refine ⟨by ipra_zle zsl low, fun a ha => le_zfloor _ _ _ hd ?_⟩
  ipra_zle zsl ha

/-- If a nonnegative multiple of the signed quotient exceeds a natural charge,
the dividend covers at least one denominator. -/
theorem floor_threshold (a : ZT n) (D R C : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (positive : Γ ⊢[PRAAx] neg (zle (ZT.ofNat R*zfloor a D-ZT.ofNat C) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] le (D+a.neg) a.pos := by
  let z := zfloor a D
  ipra_cases (lt_or_le z.neg z.pos) as [pos,other] with [positive,hd]
  · have hz : lt z.neg z.pos :: Γ ⊢[PRAAx] zle (ZT.ofNat one) z := by
      change _ ⊢[PRAAx] le (one+z.neg) (z.pos+zero)
      ipra_le! with [pos] using [lt]
    have h : lt z.neg z.pos :: Γ ⊢[PRAAx] zle (ZT.ofNat D) a := by
      ipra_zle 𝔞 D*zsl hz + zsl (zfloor_bounds a D hd).andE₁
    exact le_congr (.eqRefl _) (add_zero _) h
  · have hz : le z.pos z.neg :: Γ ⊢[PRAAx] zle z (ZT.ofNat zero) :=
      le_congr (add_zero _).eqSymm (zero_add _).eqSymm other
    apply Prf.botE _ (positive.impE ?_)
    ipra_zle 𝔞 R*zsl hz + 𝔞 C

#print axioms floor_threshold
#print axioms scaled_maximum
#print axioms scaled_offset
#print axioms scaled_reserve
#print axioms unit_offset_bounds

end LeanProofs.IPRA.Foundations.SignedFloor
