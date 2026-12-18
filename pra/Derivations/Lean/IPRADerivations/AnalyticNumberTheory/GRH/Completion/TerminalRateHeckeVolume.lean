import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget

/-! # Retain the whole Hecke saving in the chain volume

Only the positive terms of the single-lift estimate draw on the loss.
The scalar accompanying the factorization of the chain determinant and
one rounding of the global finite fee fit in the cubic allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalRateClearing (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lift (T f m b N r k β Δ : PTm n) :=
  ZT.ofNat (num 3*arch T f m b+r*β)+
    (ZT.ofNat (num 10*m*N*T)+ZT.ofNat k*(ZT.ofNat (num 6*β)-ZT.ofNat Δ))

theorem absorb (K T v f m b N r k β Δ ℓ w : PTm n) (height : ZT n)
    (hv : Γ ⊢[PRAAx] le one v)
    (scalar : Γ ⊢[PRAAx] le (K*b+one) ℓ)
    (positive : Γ ⊢[PRAAx] le
      (K*m*(num 3*arch T f m b+r*β+(num 10*m*N*T+k*(num 6*β)))) (T*w))
    (chain : Γ ⊢[PRAAx] zle (ZT.ofNat T*(height-ZT.ofNat one))
      (ZT.ofNat (K*v)*(ZT.ofNat (T*b)+ZT.ofNat m*lift T f m b N r k β Δ))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat T*height+ZT.ofNat (K*v*m*k*Δ)) (ZT.ofNat (T*v*(ℓ+w))) := by
  unfold lift at chain
  ipra_zle zsl chain + 𝔞 (T*v)*sl scalar + 𝔞 T*sl hv + 𝔞 v*sl positive

variable {Λ : List (Fm PTm 1)}

theorem volume (s : Inputs) (x t B p T v Δ : PTm 1) (height : ZT 1)
    (right : s.rightModulus = one)
    (srcF : Λ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Λ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Λ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Λ ⊢[PRAAx] le one B)
    (hv : Λ ⊢[PRAAx] le one v) :
    let o := data s x t B p
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    let m := o.lifts
    let k := o.rank
    let β := budget K T m k ℓ
    let h := lift T o.placeCount m o.base o.far (auxiliaryRank x) k β Δ
    (Λ ⊢[PRAAx] zle (ZT.ofNat T*(height-ZT.ofNat one))
      (ZT.ofNat (K*v)*(ZT.ofNat (T*o.base)+ZT.ofNat m*h))) →
    (Λ ⊢[PRAAx] zle (ZT.ofNat T*height+ZT.ofNat (K*v*m*k*Δ))
      (ZT.ofNat (T*v*(ℓ+loss s x t B)))) := by
  intro o K ℓ m k β h chain
  have cost := cofinal s x t B p T right srcF srcG large hB
  exact absorb K T v o.placeCount m o.base o.far (auxiliaryRank x) k β Δ ℓ (loss s x t B)
    height hv cost.andE₁ cost.andE₂ chain

#print axioms absorb
#print axioms volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
