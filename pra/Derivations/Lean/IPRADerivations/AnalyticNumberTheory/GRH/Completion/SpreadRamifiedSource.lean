import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedOrbitData

/-! # Integral short source at the ordinary rank fraction

The width hypothesis used in spread selection pays at most half
of the allowed dimension loss on the source grid. All counts here
refer to that grid. Its rank does not establish the dimension of
the image in the final target. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadRamifiedBudget (accuracy)
open TerminalJoinNearBound (rankFraction base farCutoff)
open TerminalLongFormBudget (rankFactor)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (identityMat integralRect)
open RationalIndependentColumns (columnCap)
open RationalFullRankSolver (fullColumns)
open SpreadTensorMatrix (rational source_columns)
open Primes (prime)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t c z f : PTm 1)

theorem source_width
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z)) :
    let K := rankFactor (farCutoff S n t) (base S n t)
    Γ ⊢[PRAAx] le one z ⋏ le (two*(K+one)*f) (succ z) := by
  intro K
  let b := base S n t
  have hb := at_base S n t srcF srcG large
  have hz : Γ ⊢[PRAAx] le one z :=
    Order.le_of_lt_succ (a := one) (le_trans hb (le_trans
      (by ipra_pow_le with [hb] : Γ ⊢[PRAAx] le b (pw b (num 9))) level))
  ipra_rcases SpreadWeightLogNear.far_cutoff_guards S n t srcF srcG large as ⟨hN,hq,fit⟩
  have room : Γ ⊢[PRAAx] le (num 80*(K+one)+num 3) (num 3*accuracy b) :=
    SpreadRamifiedBudget.room _ _ hq hN fit
  have slack : Γ ⊢[PRAAx] le (two*(K+one)) (accuracy b) := by
    apply Common.mul_cancel_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 3))
    ipra_le sl room + 74 * 𝔞 K + 77
  have width := le_trans (mul_le_mul_right f slack) (le_trans (small b f hb hf) level)
  exact .andI hz width

theorem source_loss
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z)) :
    let d := count c (succ z) f
    let s := count c z f
    let K := rankFactor (farCutoff S n t) (base S n t)
    Γ ⊢[PRAAx] le one z ⋏ le (two*(K+one)*d) (two*(K+one)*s+d) := by
  intro d s K
  have fit := source_width S n t z f srcF srcG large hf level
  exact .andI fit.andE₁ (SpreadRamifiedBudget.loss _ d s f (succ z) (Common.one_le_succ _) fit.andE₂
    (SpreadRamifiedDimension.estimates z f d s (exact_ratio c z f)).andE₂)

theorem short_grid (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hc : Γ ⊢[PRAAx] le one c) (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z)) :
    let d := count c (succ z) f
    let s := count c z f
    let W := rational c z f
    Γ ⊢[PRAAx] rankFraction S n t s d ⋏ fullColumns W d s ⋏ integralRect p W d s ⋏
      columnCap (identityMat d) W d s (natCode (pw two f)) := by
  intro d s W
  have fit := source_loss S n t c z f srcF srcG large hf level
  refine .andI ?_ (source_columns p c z f hp hc fit.andE₁)
  unfold rankFraction
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le sl fit.andE₂ + 𝔞 d

#print axioms source_loss
#print axioms short_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
