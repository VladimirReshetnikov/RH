import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmEnclosures
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareCover

/-! # Largest original-scale response budget for a computed box

Use the upper square-root endpoint at the logarithm scale. Round
the fixed factor and the coordinate radius separately. The overall
comparison retains one unit before signed floor division and one
per output column. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 12100

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds le_zfloor)
open RationalSquareCover (numAt denAt radius)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D k : PTm n}

def radiusPrice (x D : PTm n) :=
  let A := numAt x D
  let B := denAt x D
  Enclosure.atPrecision A B D (exponentBound A B)

def factorPrice (q D : PTm n) := Enclosure.atPrecision q one D (exponentBound q one)

def boxRate (x q D k : PTm n) (c : ZT n) :=
  let a := (radiusPrice x D).price
  let g := (factorPrice q D).price
  zfloor (c - ZT.ofNat one) k - (g + (a+a)) - ZT.ofNat one

theorem box_prices (x : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] (radiusPrice x D).valid D ⋏ (factorPrice q D).valid D := by
  have p := radius x hd
  exact .andI (Enclosure.of_ratio hd (le_trans p.andE₁ p.andE₂.andE₁) p.andE₁ (le_refl _))
    (Enclosure.of_ratio hd hq (le_refl one) (le_refl _))

theorem box_fits (x q D : PTm n) (c : ZT n) (hk : Γ ⊢[PRAAx] le one k) :
    let a := (radiusPrice x D).price
    let g := (factorPrice q D).price
    Γ ⊢[PRAAx] zle (ZT.ofNat k * (g + (a+a) + boxRate x q D k c + ZT.ofNat one) + ZT.ofNat one) c := by
  intro a g
  dsimp only [a,g,boxRate]
  ipra_zle zsl (zfloor_bounds (c - ZT.ofNat one) k hk).andE₁

theorem box_greatest (x q D : PTm n) {c r : ZT n} (hk : Γ ⊢[PRAAx] le one k) :
    let a := (radiusPrice x D).price
    let g := (factorPrice q D).price
    (Γ ⊢[PRAAx] zle (ZT.ofNat k * (g + (a+a) + r + ZT.ofNat one) + ZT.ofNat one) c) →
    (Γ ⊢[PRAAx] zle r (boxRate x q D k c)) := by
  intro a g fit
  have h := le_zfloor (g + (a+a) + r + ZT.ofNat one) (c - ZT.ofNat one) k hk (by ipra_zle zsl fit)
  dsimp only [a,g] at h
  unfold boxRate
  ipra_zle zsl h

#print axioms box_prices
#print axioms box_fits
#print axioms box_greatest

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
