import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelCommonResolution
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelInflatedGridMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalReportGridAcceptance
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # The literal retained grid at a single resolution for all divisors -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCommonGridAcceptance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelCommonResolution (resolution)
open ChangedLevelInflatedGridMargin (gridInput input_at_divisor_vertex)
open ChangedLevelStoredMargin (strip)
open GeneratedExponentTables (count block)
open PrincipalRightGridFormula (denominatorT firstT)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT)
open NonprincipalReportGridAcceptance (nonprincipalAt)
open RightGridVertexMargin (activeVertexContext liftGrid)

ipra_subst resolution [
  ChangedLevelUniformStoredMargin.resolution, ChangedLevelUniformStoredMargin.stage,
  ChangedLevelUniformStoredMargin.precision, ChangedLevelUniformStoredError.cost,
  ChangedLevelStoredMargin.denominator, GeneratedExponentTables.subst_count,
  RetainedTaylorEvaluationName.subst_clock, GaussianRootSchedule.subst_binaryLength,
  GaussianCoefficientNameBounds.subst_unit, ChangedLevelScheduledQuotientError.uniformCost,
  ChangedLevelScheduledPrimeError.storedCostWithCap, RetainedTaylorUniformValueBound.subst_cap,
  ChangedLevelCorrectionName.subst_radius, ChangedLevelStoredEulerCorrection.cost,
  ChangedLevelEulerFactorName.radius, LocalEulerNamedCorrectionComparison.subst_rowCost]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer the inflated margin to the original nonprincipal bit at any
shared resolution above the common floor. -/
theorem packet_accepts_at_resolution (q Q r J K L H D A B P C : PTm n)
    (hpay : Γ ⊢[PRAAx] le (resolution Q K B P) D)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hr : Γ ⊢[PRAAx] lt r (count q)) (hJK : Γ ⊢[PRAAx] le J K)
    (hL : Γ ⊢[PRAAx] le one L) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hg : Γ ⊢[PRAAx] gridInput Q K L H D A B P C) :
    let row := entry (block q) r
    Γ ⊢[PRAAx] RightGridAcceptance.nonprincipalBit (sndT row) q (fstT row) J L H D ≐ one := by
  refine GeneratedChangedLevelMargin.packet_accepts_of_stored_threshold q J L H D r hr ?_
  simp only [activeVertexContext, liftGrid, Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    PTm.subst_mul, PTm.subst_num, PrincipalRightGridFormula.subst_denominatorT,
    PrincipalRightGridFormula.subst_firstT]
  let S := denominatorT (liftGrid q) (liftGrid L) (liftGrid H) (liftGrid D)
  let Δ := le (firstT (liftGrid q) (liftGrid L) (liftGrid H) (liftGrid D)) (var 1) ::
    lt (var 0) (succ (two*liftGrid H*S)) :: lt (var 1) (succ (num 4*S)) :: (Γ.map Fm.shift).map Fm.shift
  ipra_wk [hpay, hq, hQ, hr, hJK, hL, hJ, hK, hg, hd := Gcd.shift_dvd (Gcd.shift_dvd hd)] using
    [subst_resolution, GeneratedExponentTables.subst_count, ChangedLevelInflatedGridMargin.subst_gridInput]
  have hD' := le_trans (ChangedLevelCommonResolution.resolution_positive _ _ _ _) hpay
  have hS : Δ ⊢[PRAAx] le one S := PrincipalRightGridFormula.denominator_positive _ _ _ _ hq hL hD'
  have hleft : Δ ⊢[PRAAx] le (firstT (liftGrid q) (liftGrid L) (liftGrid H) (liftGrid D)) (var 1) := Prf.hyp0
  have hright : Δ ⊢[PRAAx] le (var 1) (num 4*S) := Order.le_of_lt_succ hyp2
  have htop : Δ ⊢[PRAAx] le (var 0) (two*(S*liftGrid H)) := by
    ipra_le! with [Order.le_of_lt_succ (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 0) (succ (two*liftGrid H*S)))]
  have left := PrincipalRightGridFormula.denominator_le_of_active _ _ _ _ _ hleft
  have hs : Δ ⊢[PRAAx] strip (liftGrid J) (liftGrid K) S (liftGrid H) (var 1) (var 0) :=
    .andI hS (.andI (le_trans left (mul_le_mul_right _ (by ipra_le!)))
      (.andI hright (.andI htop (.andI hJ hK))))
  have hprod := input_at_divisor_vertex (liftGrid q) (liftGrid Q) (liftGrid K) (liftGrid L) (liftGrid H)
    (liftGrid D) (liftGrid A) (liftGrid B) (liftGrid P) (liftGrid C) (var 1) (var 0)
    hg hq hQ hd hS hleft hright htop
  exact ChangedLevelCommonResolution.stored_threshold_at (liftGrid q) (liftGrid Q)
    (liftGrid r) (liftGrid J) (liftGrid K) S (liftGrid H) (var 1) (var 0) (liftGrid A) (liftGrid B)
    (liftGrid P) (liftGrid C) (liftGrid D) hq hQ hd hr hJK hs hpay hprod

/-- A supplied margin for the actual inflated grid implies the original
acceptance bit for every live retained packet of every positive divisor.
The divisor and inflated grid share a single resolution. -/
theorem packet_accepts (q Q r J K L H A B P C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hr : Γ ⊢[PRAAx] lt r (count q)) (hJK : Γ ⊢[PRAAx] le J K)
    (hL : Γ ⊢[PRAAx] le one L) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hg : Γ ⊢[PRAAx] gridInput Q K L H (resolution Q K B P) A B P C) :
    let D := resolution Q K B P
    let row := entry (block q) r
    Γ ⊢[PRAAx] RightGridAcceptance.nonprincipalBit (sndT row) q (fstT row) J L H D ≐ one :=
  packet_accepts_at_resolution q Q r J K L H (resolution Q K B P) A B P C (le_refl _)
    hq hQ hd hr hJK hL hJ hK hg

/-- Apply the same transfer to the exact counted-resolution checker at
one report cutoff, with the requisite budget at that resolution. -/
theorem counted_packet_accepts (q Q r K N y A B P C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hr : Γ ⊢[PRAAx] lt r (count q)) (hJK : Γ ⊢[PRAAx] le (reportJT q y) K)
    (hpay : Γ ⊢[PRAAx] le (resolution Q K B P) (resolutionT q (reportLT N) (reportJT q y+num 8)))
    (hg : Γ ⊢[PRAAx] gridInput Q K (reportLT N) (reportJT q y+num 8)
      (resolutionT q (reportLT N) (reportJT q y+num 8)) A B P C) :
    let row := entry (block q) r
    Γ ⊢[PRAAx] nonprincipalAt (sndT row) q (fstT row) N y ≐ one :=
  packet_accepts_at_resolution q Q r (reportJT q y) K (reportLT N) (reportJT q y+num 8)
    (resolutionT q (reportLT N) (reportJT q y+num 8)) A B P C hpay hq hQ hd hr hJK
    (QuarticTaylorBudgets.strictBinaryLength_positive _) (le_refl _) (add_le_add_right _ hJK) hg

/-- The conditional scan theorem is closed in the object theory. -/
theorem packet_accepts_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (let q := var 0
     let Q := var 1
     let r := var 2
     let J := var 3
     let K := var 4
     let L := var 5
     let H := var 6
     let A := var 7
     let B := var 8
     let P := var 9
     let C := var 10
     let D := resolution Q K B P
     let row := entry (block q) r
     ((le one q ⋏ le one Q ⋏ dvd q Q) ⋏ (lt r (count q) ⋏ le J K) ⋏
       (le one L ⋏ le H (J+num 8) ⋏ le H (K+num 8))) ⟶
     gridInput Q K L H D A B P C ⟶
       RightGridAcceptance.nonprincipalBit (sndT row) q (fstT row) J L H D ≐ one) :=
  closeUniv 11 (.impI (.impI (packet_accepts _ _ _ _ _ _ _ _ _ _ _
    Prf.hyp1.andE₁.andE₁ Prf.hyp1.andE₁.andE₂.andE₁ Prf.hyp1.andE₁.andE₂.andE₂
    Prf.hyp1.andE₂.andE₁.andE₁ Prf.hyp1.andE₂.andE₁.andE₂
    Prf.hyp1.andE₂.andE₂.andE₁ Prf.hyp1.andE₂.andE₂.andE₂.andE₁
    Prf.hyp1.andE₂.andE₂.andE₂.andE₂ Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCommonGridAcceptance
