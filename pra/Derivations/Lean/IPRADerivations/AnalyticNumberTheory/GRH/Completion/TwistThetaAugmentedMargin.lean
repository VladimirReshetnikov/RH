import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEulerObservation
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! Turn primitive estimates for an accepted detector candidate into
the exact finite table scan at a report vertex. The primitive sample
selects the corresponding inducing packet at each augmented ordinal. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAugmentedMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ChangedLevelGridMesh (subst_centeredVertex)
open FarRightSums (ownTable)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count subst_count indexOfRaw)
open MarginFamilyCharacters (subst_ownTable)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderTwistOrdinal (table)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedPrimitivePacket (conductor primitiveOrdinal)
open TwistAuditTransfer (passRow passRows)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters candidateBit candidate_guards)
open TwistThetaEulerObservation
  (clock primitiveObservation correctionObservation retained_euler_observations principal_euler_observations)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaTableMargin (literal_table_margin tableErrorDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact primitive observation at each row of the augmented table. -/
def primitiveAt (q d o W h J S H i j : PTm n) : PTm n :=
  let a := conductor q o
  let b := primitiveOrdinal q o
  sel (eqb o (count q))
    (primitiveObservation q W h d (q*d) (indexOfRaw d (legendreRaw d)) J S H i j)
    (primitiveObservation q W h (a*d) (q*d) (entry (table a d) b) J S H i j)

/-- The analytic estimates required on one primitive row. -/
def primitiveInputs (q d o W h J S H i j g m : PTm n) : Fm PTm n :=
  let R := (q*W)*(q*W)
  lower g one (pw two (gammaExponent h)) ⋏ bounded m (R+num 3) one ⋏
    distanceBounded (qmul g (qmul (primitiveAt q d o W h J S H i j) m)) (qmul g g) (num 25) R

/-- The supplied gamma and mollifier programs use the same row index as
the augmented character scan. -/
def primitiveRows (g m : PTm 2) (q d W h J S H i j x : PTm n) : Fm PTm n :=
  let s (t : PTm n) := Syn.shift t
  .all (lt (var 0) (succ (count (s q))) ⟶ primitiveInputs (s q) (s d) (var 0)
    (s W) (s h) (s J) (s S) (s H) (s i) (s j) (inst2 g (var 0) (s x)) (inst2 m (var 0) (s x)))

/-- The actual accepted candidate satisfies the stored row test once
the primitive estimates hold at the same observation. -/
theorem passing_row (q a d x o W h J K S H i j ks g m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (candidate : Γ ⊢[PRAAx] candidateBit d (parameters q a x) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) (hS : Γ ⊢[PRAAx] le one S)
    (realPart : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W h)) (succ ks))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*W)*(q*W)))
    (estimates : Γ ⊢[PRAAx] primitiveInputs q d o W h J S H i j g m) :
    Γ ⊢[PRAAx] passRow q d K ks (centeredVertex K S H i j) (marginAtWidth q W h) o := by
  let z := centeredVertex K S H i j
  let N := q*d
  let L := primitiveAt q d o W h J S H i j
  ipra_rcases (candidate_guards d q a x candidate) as ⟨hp, _, _, hodd, cop⟩
  unfold primitiveInputs at estimates
  ipra_rcases estimates as ⟨gamma, mollifier, error⟩
  unfold passRow
  ipra_cases (Order.lt_succ_cases ho) as [retained, principal]
    with [hq, hp, hodd, cop, hS, realPart, hr, hj, hJ, hK, stage, threshold, gamma, mollifier, error]
  · let M := conductor q o*d
    let b := entry (table (conductor q o) d) (primitiveOrdinal q o)
    let L₀ := primitiveObservation q W h M N b J S H i j
    let C := correctionObservation q W h M N b J S H i j
    have read : _ ⊢[PRAAx] L ≐ L₀ := sel_zero (eqb_of_ne (Common.ne_of_lt retained))
    have bound := retained_euler_observations q d o W h J K S H i j ks
      hq hp hodd cop retained hS realPart hr hj hJ hK stage
    have e := distance_congr (qmul_congr (.eqRefl _) (qmul_congr read (.eqRefl _)))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) error
    exact literal_table_margin g L₀ m C _ q W h threshold gamma mollifier e bound.andE₁ bound.andE₂
  · let b := indexOfRaw d (legendreRaw d)
    let L₀ := primitiveObservation q W h d N b J S H i j
    let C := correctionObservation q W h d N b J S H i j
    have read : _ ⊢[PRAAx] L ≐ L₀ := sel_one (eqb_of_eq principal)
    have bound := principal_euler_observations q d W h J K S H i j ks
      hq hp hodd hS realPart hr hj hJ hK stage
    have e := distance_congr (qmul_congr (.eqRefl _) (qmul_congr read (.eqRefl _)))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) error
    have row := literal_table_margin g L₀ m C _ q W h threshold gamma mollifier e bound.andE₁ bound.andE₂
    have target : (o ≐ count q) :: Γ ⊢[PRAAx] evaluate (ownTable N (entry (table q d) (count q)) K ks) z ≐
        evaluate (ownTable N (entry (table q d) o) K ks) z := by
      ipra_congr (evaluate (ownTable (var 0) (entry (var 1) (var 2)) (var 3) (var 4)) (var 5) : PTm 6)
        with [.eqRefl N, .eqRefl (table q d), principal.eqSymm, .eqRefl K, .eqRefl ks, .eqRefl z]
        using [GaussianRationalHorner.subst_evaluate, subst_ownTable, subst_entry]
    exact lower_congr target (.eqRefl _) (.eqRefl _) row

/-- Assemble all the actual table rows at the same original vertex. -/
theorem passing_rows (g m : PTm 2) (q a d y W h J K S H i j ks x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (candidate : Γ ⊢[PRAAx] candidateBit d (parameters q a y) ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (realPart : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W h)) (succ ks))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*W)*(q*W)))
    (estimates : Γ ⊢[PRAAx] primitiveRows g m q d W h J S H i j x) :
    Γ ⊢[PRAAx] passRows q d K ks (centeredVertex K S H i j) (marginAtWidth q W h) := by
  unfold passRows
  unfold primitiveRows at estimates
  ipra_enter [ho] with [hq, candidate, hS, realPart, hr, hj, hJ, hK, stage, threshold]
    using [subst_count, subst_centeredVertex, subst_marginAtWidth, RetainedTaylorEvaluationName.subst_clock,
      clock, tableErrorDen, GaussianRootSchedule.subst_binaryLength, gammaExponent, PTm.subst_num, subst_ap2]
  ipra_scope o sh _ shifting [q, a, d, y, W, h, J, K, S, H, i, j, ks, x]
  have row := estimates.allOpen.wk.impE ho
  exact passing_row q' a' d' y' o W' h' J' K' S' H' i' j' ks' (inst2 g o x') (inst2 m o x')
    hq candidate ho hS realPart hr hj hJ hK stage threshold row

#print axioms passing_row
#print axioms passing_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAugmentedMargin
