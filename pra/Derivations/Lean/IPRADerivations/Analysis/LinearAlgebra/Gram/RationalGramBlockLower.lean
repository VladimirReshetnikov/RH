import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFloorPrice

/-! # A lower bound for the price of a single Gram block

With one short column and no auxiliary columns, three units
cover the floor, the deduction per copy and the final unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalGramLogBound

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_price_lower (e W D Z : PTm n) (N C β : ZT n)
    (he : Γ ⊢[PRAAx] le one e) (hw : Γ ⊢[PRAAx] le one W)
    (pad : Γ ⊢[PRAAx] le (num 3) Z)
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat D*C) N) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (e*D)*C)
      (ZT.ofNat W*(blockPrice e one one W Z N β-ZT.ofNat one)) := by
  have floor := (zfloor_bounds N W hw).andE₂
  ipra_zle [blockPrice] 𝔞 e*zsl paid + 𝔞 e*zsl floor + 𝔞 (e*W)*sl pad + 𝔞 W*sl he + 𝔞 e
    with 𝔞 (e*W)*ZT.toZ Γ β*natEq (monus_self (Γ := Γ) one)

#print axioms block_price_lower

end LeanProofs.IPRA.Analysis.RationalGramLogBound
