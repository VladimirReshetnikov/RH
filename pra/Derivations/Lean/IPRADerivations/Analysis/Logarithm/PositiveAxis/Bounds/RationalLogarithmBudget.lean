import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmEnclosures

/-! # Testing a signed logarithmic budget with one natural inequality

Floor the available amount before forming the exponential ceiling.
Reserving the accumulated rounding error and one more unit suffices.
With no reserve the same comparison is necessary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate.Enclosure

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds le_zfloor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : Enclosure n} {D B : PTm n} {w : ZT n}

def test (s : Enclosure n) (D : PTm n) (z : ZT n) :=
  le (s.num*bottom D z) (top D z*s.den)

def budget (s : Enclosure n) (D B : PTm n) (w : ZT n) :=
  s.test D (zfloor w B - ZT.ofNat (succ s.error))

theorem sufficient (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] s.valid D) (h : Γ ⊢[PRAAx] s.budget D B w) :
    Γ ⊢[PRAAx] zle (ZT.ofNat B*s.price) w := by
  have cap := price_of_ceiling hd hs h
  ipra_zle 𝔞 B*zsl cap + zsl (zfloor_bounds w B hb).andE₁

theorem necessary (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] s.valid D) (h : Γ ⊢[PRAAx] zle (ZT.ofNat B*s.price) w) :
    Γ ⊢[PRAAx] s.test D (zfloor w B) :=
  fits _ _ _ _ hd (under_weaken hd hs.andE₁ (le_zfloor _ _ _ hb h))

#print axioms sufficient
#print axioms necessary

end LeanProofs.IPRA.Analysis.RationalLogarithmRate.Enclosure
