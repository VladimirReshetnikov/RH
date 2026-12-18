import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmBoxRate
import IPRADerivations.Foundations.SignedFloorOffset

/-! # Paying the logarithmic cost of a box at a common scale

A bound for one column suffices for any positive number of columns.
Two units at the chosen precision pay for the two roundings. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations
open SignedFloor (zfloor zfloor_bounds le_zfloor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k d : PTm n}

def boxCost (x q K : PTm n) :=
  let a := (radiusPrice x K).price
  (factorPrice q K).price + (a + a)

/-- The comparison before division involves no column count. -/
theorem box_scale (x q K : PTm n) (v r : ZT n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat d * (boxCost x q K + r + ZT.ofNat two))
      (ZT.ofNat K * v)) :
    let a := (radiusPrice x K).price
    let g := (factorPrice q K).price
    Γ ⊢[PRAAx] zle (ZT.ofNat k * (g + (a+a) + r + ZT.ofNat one) + ZT.ofNat one)
      (zfloor (ZT.ofNat k * (ZT.ofNat K * v)) d) := by
  intro a g
  apply le_zfloor _ _ _ hd
  unfold boxCost at fit
  ipra_zle 𝔞 k * zsl fit + 𝔞 d * sl hk

def singleRate (x q K d : PTm n) (v : ZT n) :=
  zfloor (ZT.ofNat K * v) d - boxCost x q K - ZT.ofNat two

theorem single_fits (x q K : PTm n) (v : ZT n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] zle (ZT.ofNat d * (boxCost x q K + singleRate x q K d v + ZT.ofNat two))
      (ZT.ofNat K * v) := by
  unfold singleRate
  ipra_zle zsl (zfloor_bounds (ZT.ofNat K * v) d hd).andE₁

theorem single_bounds (x q K : PTm n) (v : ZT n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) :
    let b := boxRate x q K k (zfloor (ZT.ofNat k * (ZT.ofNat K * v)) d)
    let a := singleRate x q K d v
    Γ ⊢[PRAAx] zle a b ⋏ zle b (a + ZT.ofNat one) := by
  intro b a
  refine .andI (box_greatest x q K hk (box_scale x q K v a hd hk (single_fits x q K v hd))) ?_
  have w := SignedFloor.unit_offset_bounds (ZT.ofNat K * v) hd hk
  dsimp only [a,b,singleRate,boxCost,boxRate]
  ipra_zle zsl w.andE₂

#print axioms box_scale
#print axioms single_fits
#print axioms single_bounds

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
