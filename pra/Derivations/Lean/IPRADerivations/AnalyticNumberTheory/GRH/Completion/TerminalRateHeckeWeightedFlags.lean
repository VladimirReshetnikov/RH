import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowImages
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionWeighted

/-! # A rank-dependent local defect at the two chosen primes

Retain the rank multiplier only on the defect. The Selmer and
ramification losses each use their dyadic bound, and the class and
group-order contributions enter once per selected diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open PrimePowerDyadic (weightedLoss)
open Primes (prime)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ q p b r O G J t : PTm n}

def twistIntegral (r f ℓ G : PTm n) := (num 4*f+num 3)*r*val ℓ G

def denominatorLoss (r f ℓ O G J : PTm n) :=
  let t := num 5*r
  let h := pw r (num 8)
  t*val ℓ O + (num 8*f*t + two + ((num 4*t+one)*pw h (num 22)+h) + one)*val ℓ G + val ℓ J

theorem weighted_loss (k w L f : PTm n) (v sel ram : ZT n)
    (hp : Γ ⊢[PRAAx] prime ℓ)
    (hm : Γ ⊢[PRAAx] le one (q*p)) (hc : Γ ⊢[PRAAx] le one (crystalline b r))
    (ho : Γ ⊢[PRAAx] le one O) (hg : Γ ⊢[PRAAx] le one G) (hj : Γ ⊢[PRAAx] le one J)
    (ht : Γ ⊢[PRAAx] le t (num 5*r))
    (hs : Γ ⊢[PRAAx] zle (ZT.ofNat (pw two ℓ)*(sel-ZT.ofNat (twistIntegral r f ℓ G))) (ZT.ofNat one))
    (hr : Γ ⊢[PRAAx] zle (ZT.ofNat (pw two ℓ)*(ram-ZT.ofNat (twistIntegral r f ℓ G))) (ZT.ofNat one))
    (loss : Γ ⊢[PRAAx] zle (ZT.ofNat k*v) (ZT.ofNat k*(sel + ZT.ofNat (two*t)*ram) +
      ZT.ofNat (w*L*(b*val ℓ (q*p) + val ℓ (crystalline b r)) +
        k*denominatorLoss r f ℓ O G J))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (k*pw two ℓ)*v)
      (ZT.ofNat (weightedLoss ℓ (defectInput q p b r) (classInput O G J r f)
        L k (twistCount r) w)) := by
  have adjust : Γ ⊢[PRAAx] zle (ZT.ofNat k*v)
      (ZT.ofNat k*((sel-ZT.ofNat (twistIntegral r f ℓ G)) +
          ZT.ofNat (two*t)*(ram-ZT.ofNat (twistIntegral r f ℓ G))) +
        ZT.ofNat (w*L*(b*val ℓ (q*p) + val ℓ (crystalline b r)) +
          k*(num 5*r*val ℓ O + groupExponent r f*val ℓ G + val ℓ J))) := by
    unfold denominatorLoss at loss
    unfold groupExponent twistCount twistIntegral
    ipra_zle zsl loss + 𝔞 (two*k*((num 4*f+num 3)*r*val ℓ G))*sl ht
  unfold weightedLoss twistCount
  ipra_zle 𝔞 (pw two ℓ)*zsl adjust + 𝔞 k*zsl hs + 𝔞 (two*k*t)*zsl hr + 𝔞 (two*k)*sl ht
    with 𝔞 (w*L*pw two ℓ)*natEq (defect_value hp hm hc) +
      𝔞 (k*pw two ℓ)*natEq (class_value r f hp ho hg hj)

#print axioms weighted_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Projection atIndex indexed at_index)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (s : Inputs) (t B D : PTm 1)
  (z : Chart) (q₁ q₂ : PTm 1)

def weightedFlags (O J : PTm 1) (F : Projection.FlagData 2) (X w : PTm 2) :=
  let x := cutoffCoordinate
  let b := cofinalBase s x t
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q₁ q₂ b a
  let H := classInput O (classOrder q₁ q₂ a f) J a f
  let o := data s x t B (level s x t D)
  let idx := fun u => atIndex (atIndex u)
  I.projection.weightedFlags (idx (z.extent o)) (idx A) (idx H)
    (idx (defectFactor o.placeCount o.lifts)) (idx o.rank)
    (idx (twistCount a)) (idx z.clearing) F X w

theorem windowOperators_of_weighted (O J : PTm 1) (F : Projection.FlagData 2) (X w : PTm 2)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let n := atIndex (quo o.rank two)
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ n
    (Λ ⊢[PRAAx] I.weightedFlags s t B D z q₁ q₂ O J F X w) →
    (Λ ⊢[PRAAx] I.windowOperators s t B D z q₁ q₂ O J
      (I.projection.flagEntry (I.projection.restrictedFlags F)) F.W) := by
  intro x o n Δ Λ flags
  have k := (image_bits s x t B (level s x t D) right srcF srcG large hB).andE₁
  have k₁ : Δ ⊢[PRAAx] le one (atIndex o.rank) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index o.lifts k
  have k₂ : Λ ⊢[PRAAx] le one (atIndex (atIndex o.rank)) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index n k₁
  exact Projection.capped_of_weighted k₂ flags

#print axioms windowOperators_of_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
