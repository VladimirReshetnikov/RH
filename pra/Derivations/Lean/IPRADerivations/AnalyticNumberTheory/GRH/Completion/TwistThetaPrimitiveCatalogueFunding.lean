import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaScheduledPrimitiveScores
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCatalogueFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCatalogueSize
import IPRADerivations.Core.BinderTactics

/-! The literal primitive score matrix meets the scheduled detector
budget after summing its retained and principal columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueFunding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add)
open RationalConvexSecants (scale)
open RationalFiniteFubini (row rowFirst rowSumBody row_sum_at)
open GeneratedExponentTables (count subst_count)
open TwistChoiceCount (primeBound meanConst)
open TwistChoiceSelection (markedBody parameters)
open TwistThetaCatalogueFunding (catalogue_total_le)
open TwistThetaCatalogueSize (augmented_count_le)
open TwistThetaDetectorFubini (markedEntries weightedEntries marked_row_at marked_entry_at column_first_moment)
open TwistThetaDetectorGrid (panelCount meshFactor)
open TwistThetaDetectorSamples (gridData samplePanels harmonicWeight)
open TwistThetaDetectorSchedule (timeCutoff timeRoot subst_timeCutoff subst_timeRoot)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaMarkedFirstMoment (firstMoment first_moment_congr first_moment_additive)
open TwistThetaScheduledCharacterScore (scoreTotal scoreTotalAtCutoff)
open TwistThetaScheduledPrimitiveScores (retained_scores principal_scores
  retained_scores_at_width principal_scores_at_width)
open TwistThetaPrimitiveCatalogueEntries (scores catalogueData subst_catalogueData
  pairedScore retainedChart principalChart subst_retainedChart subst_principalChart
  retained_entry principal_entry chartAtTime scoresAtTime catalogueDataAtTime subst_catalogueDataAtTime
  retainedChartAtTime principalChartAtTime subst_retainedChartAtTime subst_principalChartAtTime
  retained_entry_at_time principal_entry_at_time)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaRetainedPrimitiveData (thetaParity data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev panels (f : PTm 2) : PTm 3 := weightedEntries (samplePanels f) harmonicWeight

private theorem paired_score_at (f g : PTm 2) (i P d : PTm n) :
    Γ ⊢[PRAAx] pairedScore f g i (pairT P d) ≐ add (row (panels f) i P d) (row (panels g) i P d) := by
  have rows (u : PTm 2) : Γ ⊢[PRAAx] TwistThetaPrimitiveCatalogueEntries.scoreAt u i (pairT P d) ≐
      row (panels u) i P d :=
    RationalSumSegments.sum_congr _ (fst_pair P d) (congrPairT (.eqRefl i) (snd_pair P d))
  exact add_congr (rows f) (rows g)

private theorem marked_rows_read (detector : PTm 2) (values : PTm 3) (X P Y d : PTm n) :
    Γ ⊢[PRAAx] rowFirst (markedEntries detector values) X P (pairT Y d) ≐
      firstMoment detector (rowSumBody values) X Y (pairT P d) := by
  apply first_moment_congr
  ipra_enter [_hi] using [subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let P' := Syn.shift P
  let Y' := Syn.shift Y
  let d' := Syn.shift d
  have total := (row_sum_at (Γ := Δ) (markedEntries detector values) i P' (pairT Y' d')).eqTrans
    (marked_row_at detector values i P' Y' d')
  have read := row_sum_at (Γ := Δ) values i P' d'
  exact total.eqTrans
    (multiply_congr (.eqRefl (natCode (inst2 (markedBody detector) (succ i) Y'))) read.eqSymm)

/-- The sum of a character's paired score entries is the sum of the two
literal marked time folds at that same character chart. -/
private theorem paired_column_eq (detector f g : PTm 2) (values : PTm 3) (o X Y v P d : PTm n)
    (entries : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      (inst3 values (var 0) (Syn.shift o) (Syn.shift v) ≐
        pairedScore f g (var 0) (pairT (Syn.shift P) (Syn.shift d))))) :
    Γ ⊢[PRAAx] firstMoment detector (GaussianRationalFubini.columnBody values) X Y (pairT o v) ≐
      add (rowFirst (markedEntries detector (panels f)) X P (pairT Y d))
        (rowFirst (markedEntries detector (panels g)) X P (pairT Y d)) := by
  let r := rowSumBody (panels f)
  let s := rowSumBody (panels g)
  let x := pairT P d
  let M := markedEntries detector values
  have exactColumn : Γ ⊢[PRAAx] RationalFiniteFubini.column M o X (pairT Y v) ≐
      firstMoment detector (add r s) X Y x := by
    apply first_moment_congr
    ipra_enter [hi] using [x, subst_pairT]
    let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let o' := Syn.shift o
    let Y' := Syn.shift Y
    let v' := Syn.shift v
    let P' := Syn.shift P
    let d' := Syn.shift d
    let x' := pairT P' d'
    have marked := (GaussianRationalFubini.column_entry (Γ := Δ) M i o' (pairT Y' v')).eqTrans
      (marked_entry_at detector values i o' Y' v')
    have score := (Prf.impE entries.allOpen.wk hi).eqTrans (paired_score_at f g i P' d')
    have both := add_congr (row_sum_at (Γ := Δ) (panels f) i P' d').eqSymm
      (row_sum_at (panels g) i P' d').eqSymm
    have read := marked.eqTrans (multiply_congr (.eqRefl _) (score.eqTrans both))
    simp only [GaussianRationalFubini.column_body_at] at read
    simpa only [scale, inst2, RationalArithmetic.subst_add, Syn.shift, Δ, i, o', v', x', Y', P', d', M]
      using read
  have original := column_first_moment (Γ := Γ) detector values o X Y v
  exact original.eqSymm.eqTrans (exactColumn.eqTrans
    ((first_moment_additive detector r s X Y x).eqTrans
      (add_congr (marked_rows_read detector (panels f) X P Y d).eqSymm
        (marked_rows_read detector (panels g) X P Y d).eqSymm)))

private theorem retained_column (detector : PTm 2) (q k h o s p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let T := timeCutoff q k h
    Γ ⊢[PRAAx] rationalLE
      (firstMoment detector (GaussianRationalFubini.columnBody scores) (primeBound q k h) (parameters q a y)
        (pairT o (catalogueData q k h s p z)))
      (fraction (meanConst k*(T*T)*timeRoot q k h) one) := by
  intro T
  let j := thetaParity q o
  let x := data q o s
  let N := coefficientCutoff T
  let K := meshFactor T N
  let P := panelCount K T
  let d := gridData N K T j p x z (rootScale T)
  let v := catalogueData q k h s p z
  have read := paired_column_eq (Γ := Γ) detector characterBody mobiusCharacterBody scores
    o (primeBound q k h) (parameters q a y) v P d (by
    ipra_enter [_hi] with [ho] using [v, subst_catalogueData, subst_count]
    have chartRead : pairT (Syn.shift P) (Syn.shift d) = retainedChart (Syn.shift q)
        (Syn.shift k) (Syn.shift h) (Syn.shift o) (Syn.shift s) (Syn.shift p) (Syn.shift z) := by
      calc
        _ = Syn.shift (retainedChart q k h o s p z) := by
          change _ = Syn.shift (pairT P d)
          simp only [Syn.shift, subst_pairT]
        _ = _ := by simp only [Syn.shift, subst_retainedChart]
    simp only [Syn.shift] at chartRead
    rw [chartRead]
    exact retained_entry (var 0) (Syn.shift o) (Syn.shift q) (Syn.shift k) (Syn.shift h)
      (Syn.shift s) (Syn.shift p) (Syn.shift z) ho)
  exact rationalLE_congr read.eqSymm (.eqRefl _) (retained_scores detector q k h o s p z pᵣ a y hq hk ho)

private theorem principal_column (detector : PTm 2) (q k h o s p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] o ≐ count q) :
    let T := timeCutoff q k h
    Γ ⊢[PRAAx] rationalLE
      (firstMoment detector (GaussianRationalFubini.columnBody scores) (primeBound q k h) (parameters q a y)
        (pairT o (catalogueData q k h s p z)))
      (fraction (meanConst k*(T*T)*timeRoot q k h) one) := by
  intro T
  let N := coefficientCutoff T
  let K := meshFactor T N
  let P := panelCount K T
  let d := gridData N K T one p zero z (rootScale T)
  let v := catalogueData q k h s p z
  have read := paired_column_eq (Γ := Γ) detector plainBody mobiusBody scores
    o (primeBound q k h) (parameters q a y) v P d (by
    ipra_enter [_hi] with [ho] using [v, subst_catalogueData, subst_count]
    have chartRead : pairT (Syn.shift P) (Syn.shift d) = principalChart (Syn.shift q)
        (Syn.shift k) (Syn.shift h) (Syn.shift p) (Syn.shift z) := by
      calc
        _ = Syn.shift (principalChart q k h p z) := by
          change _ = Syn.shift (pairT P d)
          simp only [Syn.shift, subst_pairT]
        _ = _ := by simp only [Syn.shift, subst_principalChart]
    simp only [Syn.shift] at chartRead
    rw [chartRead]
    exact principal_entry (var 0) (Syn.shift o) (Syn.shift q) (Syn.shift k) (Syn.shift h)
      (Syn.shift s) (Syn.shift p) (Syn.shift z) ho)
  exact rationalLE_congr read.eqSymm (.eqRefl _) (principal_scores detector q k h p z pᵣ a y hq hk)

ipra_subst primeBound [TwistChoiceCount.width, TwistChoiceCount.widthExponent,
  TwistChoiceCount.slack, meanConst, TwistChoiceCount.gammaExponent]
ipra_subst meanConst

/-- At the scheduled prime cutoff the marked sum of all literal character
scores uses the uniform two-amplitude budget for at most q columns. -/
theorem catalogue_paid (detector : PTm 2) (q k h s p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) :
    let T := timeCutoff q k h
    Γ ⊢[PRAAx] rationalLE
      (rowFirst (markedEntries detector scores) (primeBound q k h) (succ (count q))
        (pairT (parameters q a y) (catalogueData q k h s p z)))
      (fraction (q*(meanConst k*(T*T)*timeRoot q k h)) one) := by
  intro T
  let D := primeBound q k h
  let Y := parameters q a y
  let v := catalogueData q k h s p z
  let A := meanConst k*(T*T)*timeRoot q k h
  refine catalogue_total_le detector scores D (succ (count q)) q Y v A one (augmented_count_le q hq) (le_refl one) ?_
  ipra_enter [ho] with [hq, hk] using [D, Y, v, A, T, subst_count, subst_pairT, subst_catalogueData,
    subst_primeBound, subst_meanConst, subst_timeCutoff, subst_timeRoot, subst_fraction]
  let o : PTm (n+1) := var 0
  let q' := Syn.shift q
  let k' := Syn.shift k
  let h' := Syn.shift h
  let s' := Syn.shift s
  let p' := Syn.shift p
  let z' := Syn.shift z
  let pᵣ' := Syn.shift pᵣ
  let a' := Syn.shift a
  let y' := Syn.shift y
  ipra_cases (Order.lt_succ_cases ho) as [retained, principal] with [hq, hk]
  · exact retained_column detector q' k' h' o s' p' z' pᵣ' a' y' hq hk retained
  · exact principal_column detector q' k' h' o s' p' z' pᵣ' a' y' hq hk principal

private theorem paid_time_column (detector f g : PTm 2) (o D T j p x z Y v A : PTm n)
    (entries : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      (inst3 scoresAtTime (var 0) (Syn.shift o) (Syn.shift v) ≐
        pairedScore f g (var 0) (Syn.shift (chartAtTime T j p x z)))))
    (budget : Γ ⊢[PRAAx] rationalLE
      (add (scoreTotalAtCutoff f detector D T j p x z Y) (scoreTotalAtCutoff g detector D T j p x z Y))
      (fraction A one)) :
    Γ ⊢[PRAAx] rationalLE
      (firstMoment detector (GaussianRationalFubini.columnBody scoresAtTime) D Y (pairT o v))
      (fraction A one) := by
  let N := coefficientCutoff T
  let K := meshFactor T N
  let P := panelCount K T
  let d := gridData N K T j p x z (rootScale T)
  have read := paired_column_eq detector f g scoresAtTime o D Y v P d (by
    simpa only [chartAtTime, Syn.shift, subst_pairT, P, d, K, N] using entries)
  exact rationalLE_congr read.eqSymm (.eqRefl _) budget

/-- The exact marked catalogue budget, uniformly over all positive widths. -/
theorem catalogue_paid_at_width (detector : PTm 2) (q k W s p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k) :
    let T := pw (q*W) k
    let D := pw q (pred (two*k))*pw W (two*k)
    Γ ⊢[PRAAx] rationalLE
      (rowFirst (markedEntries detector scoresAtTime) D (succ (count q))
        (pairT (parameters q a y) (catalogueDataAtTime q T s p z)))
      (fraction (q*(meanConst k*(T*T)*(q*W))) one) := by
  intro T D
  let Y := parameters q a y
  let v := catalogueDataAtTime q T s p z
  let A := meanConst k*(T*T)*(q*W)
  refine catalogue_total_le detector scoresAtTime D (succ (count q)) q Y v A one
    (augmented_count_le q hq) (le_refl one) ?_
  ipra_enter [ho] with [hq, hW, hk] using [D, Y, v, A, T, subst_count, subst_pairT,
    subst_catalogueDataAtTime, subst_meanConst, subst_fraction]
  let o : PTm (n+1) := var 0
  let q' := Syn.shift q
  let k' := Syn.shift k
  let W' := Syn.shift W
  let s' := Syn.shift s
  let p' := Syn.shift p
  let z' := Syn.shift z
  let pᵣ' := Syn.shift pᵣ
  let a' := Syn.shift a
  let y' := Syn.shift y
  let T' := pw (q'*W') k'
  let D' := pw q' (pred (two*k'))*pw W' (two*k')
  let Y' := parameters q' a' y'
  let v' := catalogueDataAtTime q' T' s' p' z'
  let A' := meanConst k'*(T'*T')*(q'*W')
  ipra_cases (Order.lt_succ_cases ho) as [retained, principal] with [hq, hW, hk]
  · let j := thetaParity q' o
    let x := data q' o s'
    refine paid_time_column detector characterBody mobiusCharacterBody o D' T' j p' x z' Y' v' A' ?_
      (retained_scores_at_width detector q' k' W' o s' p' z' pᵣ' a' y' hq hW hk retained)
    ipra_enter [_hi] with [retained] using [v', T', j, x, subst_catalogueDataAtTime,
      subst_retainedChartAtTime, TwistThetaPrimitiveCatalogueEntries.subst_chartAtTime,
      TwistThetaPrimitiveCatalogueEntries.subst_thetaParity,
      TwistThetaPrimitiveCatalogueEntries.subst_data, subst_count]
    exact retained_entry_at_time (var 0) (Syn.shift o) (Syn.shift q') (pw (Syn.shift q'*Syn.shift W') (Syn.shift k'))
      (Syn.shift s') (Syn.shift p') (Syn.shift z') retained
  · refine paid_time_column detector plainBody mobiusBody o D' T' one p' zero z' Y' v' A' ?_
      (principal_scores_at_width detector q' k' W' p' z' pᵣ' a' y' hq hW hk)
    ipra_enter [_hi] with [principal] using [v', T', subst_catalogueDataAtTime,
      TwistThetaPrimitiveCatalogueEntries.subst_chartAtTime, subst_count]
    exact principal_entry_at_time (var 0) (Syn.shift o) (Syn.shift q') (pw (Syn.shift q'*Syn.shift W') (Syn.shift k'))
      (Syn.shift s') (Syn.shift p') (Syn.shift z') principal

#print axioms catalogue_paid_at_width
#print axioms catalogue_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueFunding
