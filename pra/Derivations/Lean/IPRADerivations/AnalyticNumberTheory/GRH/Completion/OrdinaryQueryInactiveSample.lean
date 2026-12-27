import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampledPrime

/-! # Removing inactive integral primes from the sampled norm test -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedWeightedNatural (signed_nat_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalLogarithmRate (lowerMeshNum lowerMeshDen)
open RationalPrimeValuation (value value_nonnegative_of_integral value_nonnegative_of_lt)
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (thresholdRow threshold_off withLog levelThreshold)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit small_zero_at_cutoff)
open TerminalRateHeckeBudget (unitRow)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request) (M d l : PTm 1) {p : PTm 1}

private theorem unit_nonnegative (z : SourceData) (p : PTm 1) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) ((unitRow z).val p (var 0)) := by
  unfold unitRow LeanProofs.IPRA.Foundations.SignedWeightedFubini.row
  rw [signed_nat_val]
  exact add_le_add_right _ (zero_le _)

theorem localAt_nonpositive (i : PTm 1) {T : ZT 1}
    (ht : Γ ⊢[PRAAx] zle T (ZT.ofNat zero))
    (hg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p w.gram))
    (hy : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p w.lifts)) :
    Γ ⊢[PRAAx] w.localAt q d l p i T := by
  let z := principalData q q.tailOrder one
  let F := w.factors
  let h := F.degree*F.power
  let e := F.error q
  have unit := unit_nonnegative (Γ := Γ) z p
  dsimp only [localAt]
  refine zle_of_comb (𝔞 (h*e.remainder) + 𝔞 (pw two p)*(
    𝔞 two*𝔞 (h*w.rank)*zsl ht + 𝔞 two*𝔞 (F.degree*i) +
    𝔞 (nearRank cutoffCoordinate*F.power)*(zsl hg + zsl hy) +
    𝔞 z.lifts*(𝔞 (w.dimension*(auxiliaryRank cutoffCoordinate+z.rank))*𝔞 (val p d) +
      𝔞 (w.dimension*z.rank*l)*zsl unit) + 𝔞 (h*e.copies*e.exponent*val p e.order))) ?_ (by znn)
  zsimp
  simp only [h,e,F,z,Q.mk_zero,map_zero]
  ring

theorem off_threshold (z : SourceData)
    (off : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero) :
    Γ ⊢[PRAAx] zle ((thresholdRow z).val p (var 0)) (ZT.ofNat zero) := by
  refine IntOrder.zle_congr (ZT.toZ_eq (threshold_off z p off)).symm rfl ?_
  unfold levelThreshold
  ipra_zle 𝔞 (eqb p z.exceptionPrime*(two*z.lifts*z.placeCount*z.base))

theorem sampled_of_inactive (hp : Γ ⊢[PRAAx] prime p)
    (off : let z := principalData q q.tailOrder one
           Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero)
    (hg : Γ ⊢[PRAAx] integral p w.gram) (hy : Γ ⊢[PRAAx] integral p w.lifts) :
    Γ ⊢[PRAAx] w.sampledValue q M d l p := by
  let z := principalData q q.tailOrder one
  let y := withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)
  exact w.localAt_nonpositive q d l _ (off_threshold y off)
    (value_nonnegative_of_integral hp hg) (value_nonnegative_of_integral hp hy)

theorem sampled_after (hp : Γ ⊢[PRAAx] prime p)
    (far : Γ ⊢[PRAAx] le (principalData q q.tailOrder one).far p)
    (hg : Γ ⊢[PRAAx] lt (denominatorOf w.gram) p)
    (hy : Γ ⊢[PRAAx] lt (denominatorOf w.lifts) p) :
    Γ ⊢[PRAAx] w.sampledValue q M d l p := by
  let z := principalData q q.tailOrder one
  let y := withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)
  exact w.localAt_nonpositive q d l _ (off_threshold y (small_zero_at_cutoff _ _ _ far))
    (value_nonnegative_of_lt hp hg) (value_nonnegative_of_lt hp hy)

#print axioms off_threshold
#print axioms localAt_nonpositive
#print axioms sampled_of_inactive
#print axioms sampled_after

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
