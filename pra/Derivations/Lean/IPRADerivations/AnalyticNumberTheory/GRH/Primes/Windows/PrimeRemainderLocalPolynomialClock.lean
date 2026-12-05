import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedLocalMean
import IPRADerivations.Core.BinderTactics

/-! The center floor required by the original retained local polynomial
is paid by a finite sum over the same base and twisted ordinals. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GeneratedExponentTables (count)
open PrimeRemainderRetainedLocalRows (ordinalsReady)
open PrimeRemainderSignedLocalMean (baseOrdinals centersPaid base_ordinals_ready twist_ordinals_ready)
open PrimeRemainderTwistOrdinal (table)
open RetainedAxisCenter (centerClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_real_clock {k : ℕ} (σ : Fin n → PTm k) (q : PTm n) :
    Syn.subst σ (RetainedRealAxisCenter.centerClock q) = RetainedRealAxisCenter.centerClock (Syn.subst σ q) := by
  change Syn.subst σ (GaussianRootSchedule.binaryLength
    ((two+RawCharacterPrunedSampling.stridedComparisonCost q zero (num 16))*(num 16*q))) =
      GaussianRootSchedule.binaryLength
        ((two+RawCharacterPrunedSampling.stridedComparisonCost (Syn.subst σ q) zero (num 16))*(num 16*Syn.subst σ q))
  simp [RawCharacterPrunedSampling.subst_stridedComparisonCost,two,PTm.subst_num]

private theorem subst_axis_clock {k : ℕ} (σ : Fin n → PTm k) (q o J : PTm n) :
    Syn.subst σ (centerClock q o J) = centerClock (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ J) := by
  simp [RetainedAxisCenter.centerClock,subst_real_clock,RetainedNonrealAxisCenter.centerClock,
    RetainedNonrealAxisCenter.branchClock,RetainedNonrealAxisCenter.shift,RetainedNonrealAxisCenter.cutoff,
    NonrealEulerApproximateCenterPayment.shiftDenominator,NonrealEulerCenterPayment.cubeScale,
    NonrealEulerCenterPayment.requiredDenominator,RetainedEulerCenterReadback.lipschitz,RetainedEulerCenterReadback.squareCap,
    RetainedTaylorValueLipschitz.cap,RetainedTaylorUniformValueBound.cap,
    PrincipalFactorialEulerProduct.minimum,PrincipalFactorialEulerProduct.shortStage,
    CofinalFactorialEulerProduct.commonFloor,CofinalFactorialEulerProduct.cost,CofinalFactorialEulerProduct.height,
    ChangedLevelNamedEulerQuotient.sourceData,ChangedLevelNamedEulerQuotient.correctionData,
    ChangedLevelCorrectionName.radius,ChangedLevelCorrectionName.budget,ChangedLevelEulerFactorName.radius,
    GeneratedCharacterSquare.squareIndex,GeneratedExponentTables.indexOfRaw,
    LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,FactorialLevelEulerProduct.modulus,Products.fact,quo,LeanProofs.IPRA.Foundations.GapDecision.zabs,pw,one,two,PTm.subst_num]

private def clockSchema : PTm 4 := centerClock (var 1) (entry (var 3) (var 0)) (var 2)

private def clockBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 2 (var 1))) clockSchema

private def clockData (q J O : PTm n) : PTm n := pairVector 2 ![q,J,O]

private theorem clock_at (q J O i : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody i (clockData q J O) ≐ centerClock q (entry O i) J := by
  have read := subst_pairVector_eq (Γ := Γ) clockSchema i ![q,J,O]
  change Γ ⊢[PRAAx] inst2 clockBody i (clockData q J O) ≐ Syn.subst ![i,q,J,O] clockSchema at read
  simpa [clockSchema,subst_axis_clock,subst_entry] using read

private def ordinalStage (q J O N : PTm n) : PTm n := ap2 (sumF clockBody) N (clockData q J O)

ipra_subst ordinalStage [clockData,pairVector,subst_pairT,subst_ap2]

private theorem centers_at_stage (q J O N s : PTm n)
    (hs : Γ ⊢[PRAAx] le (ordinalStage q J O N) s) : Γ ⊢[PRAAx] centersPaid q J s O N := by
  unfold centersPaid
  ipra_enter [hi] with [hs] using [subst_ordinalStage]
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  have pay := le_congr (clock_at (sh q) (sh J) (sh O) i) (.eqRefl _) (term_le_sum clockBody hi)
  exact le_trans pay hs

/-- A common stage for the original local chart center floor, independent
of the fine vertex. Base and twist stages can each be chosen later. -/
def localCenterStage (q d J : PTm n) : PTm n :=
  ordinalStage q J (baseOrdinals q) (count q)+ordinalStage (q*d) J (table q d) (succ (count q))

theorem ordinals_ready_at_stage (q d J sBase sTwist : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hBase : Γ ⊢[PRAAx] le (localCenterStage q d J) sBase) (hTwist : Γ ⊢[PRAAx] le (localCenterStage q d J) sTwist) :
    Γ ⊢[PRAAx] ordinalsReady q J sBase (baseOrdinals q) (count q) ⋏
      ordinalsReady (q*d) J sTwist (table q d) (succ (count q)) :=
  .andI (base_ordinals_ready q J sBase (centers_at_stage _ _ _ _ _ (le_trans (le_add_right _ _) hBase)))
    (twist_ordinals_ready q d J sTwist hq hd ho hc (centers_at_stage _ _ _ _ _ (le_trans (le_add_left _ _) hTwist)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialClock
