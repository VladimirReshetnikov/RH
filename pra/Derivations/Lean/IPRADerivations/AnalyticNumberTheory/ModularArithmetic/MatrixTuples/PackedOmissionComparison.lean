import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOmissionEstimate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedCoarseSums

/-! # From the unfiltered coarse trace to the listed trace

Split the requested tolerance equally between the comparison at
the original level and the loss from the signature test. -/

set_option autoImplicit false
set_option maxHeartbeats 1210000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (near)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K C R W F D E : PTm 2}
  {p a m h L u U x N M w f d e X B T v : PTm n}

theorem omissionEstimate.coarse (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] le one T)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u)
    (s : Γ ⊢[PRAAx] signaturePrefix G R p a m h L (readingContext p a m h U x f) M u)
    (raw : Γ ⊢[PRAAx] near B (coarseIntegral deepLifts W p m
      (keyCount p a m h) (listedLiftArgs p a m h) w X) (two*T))
    (est : Γ ⊢[PRAAx] omissionEstimate G K C (coarseTerms deepLifts W) F D E
      p a m h L (readingContext p a m h U x f) N M u
      (coarseArgs p m (listedLiftArgs p a m h) w X) v d e (two*T)) :
    let z := readingContext p a m h U x f
    Γ ⊢[PRAAx] near B (coarseIntegral deepLifts (listedWeights G W) p m
      (keyCount p a m h) (listedLiftArgs p a m h) (listedArgs L z w) X) T := by
  refine near.join ht raw ?_
  have loss := omissionEstimate.retain hp hm (Common.one_le_two_mul _ ht) c s est
  exact near.congr (.eqRefl _) (coarseIntegral.listed G W p a m h L U x f w _ X).eqSymm loss

#print axioms omissionEstimate.coarse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
