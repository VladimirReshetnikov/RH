import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalRawFiniteCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalRawChart
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-! # The actual nonprincipal cap on both original horizontal circles -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalCircleCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexQuarticDyadicTail (dyadic)
open CountedDiskCauchyUnitCircle (unitCircleCap subst_unitCircleCap)
open CountedDiskPrincipalBoundaryPhase (phase_bound_from_coordinate)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (block count subst_count)
open NonprincipalExponentTaylorSplit (roots)
open RawCharacterPrecision (cutoffClock)
open RetainedFullReportEvaluatorAgreement (rawData)
open RetainedHorizontalMarkOfSplit (nonprincipalChart normBounds)
open RetainedHorizontalNonprincipalCenter (bin_center_lower)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedHorizontalNonprincipalChart (sourceTable subst_sourceTable scorer_against_raw_at scorerCircleCap
  binScorerCircleCap nonprincipalBinChart bin_split_circle_cap prescribed_nonprincipal_mark)
open RetainedHorizontalRawChart (queryDen queryRe queryPos queryNeg bin_query_guards)
open RetainedHorizontalWideChart (atPoint binAtPoint bin_query_inside)
open RetainedNonprincipalRawFiniteCap (raw_finite_cap)
open RetainedRadiusMark (radiusMark)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_clock_room (q t : PTm n) (ht : Γ ⊢[PRAAx] le two t) :
    let M := dyadic t
    let p := cutoffClock q t
    Γ ⊢[PRAAx] le (q*M) (unit p) ⋏ le (num 3*M) (unit p) := by
  intro M p
  have eq : Γ ⊢[PRAAx] unit p ≐ (unit q*unit t)*M := by
    unfold p cutoffClock M dyadic unit
    ipra_pow_eq
  have qbig : Γ ⊢[PRAAx] le q (unit q*unit t) := by
    have hq : Γ ⊢[PRAAx] le (succ q) (unit q) := RationalClosure.succ_le_two_pow q
    ipra_le! with [hq, mul_le_mul_left (unit q) (unit_positive (Γ := Γ) t)]
  have t4 : Γ ⊢[PRAAx] le (num 4) (unit t) :=
    le_congr (pw_numeral 2 2) (.eqRefl _) (GaussianExponentialReference.unit_monotone ht)
  have three : Γ ⊢[PRAAx] le (num 3) (unit q*unit t) :=
    by ipra_le! with [t4, mul_le_mul_right (unit t) (unit_positive q)]
  ipra_split
  · ipra_le! with [eq, mul_le_mul_right M qbig]
  · ipra_le! with [eq, mul_le_mul_right M three]

/-- A cap for the literal later strided name on the original positive raw
arguments. The initial cutoff still starts at term one. -/
theorem strided_cap_of_phase_bound (q ordinal a b tpos tneg den R Rclock V s : PTm n)
    (hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den Rclock (num 16))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hs : Γ ⊢[PRAAx] le (num 26) s) (hV : Γ ⊢[PRAAx] le one V)
    (hVs : Γ ⊢[PRAAx] le V (s+Rclock)) (hStart : Γ ⊢[PRAAx] le R (q*V)) :
    Γ ⊢[PRAAx] bounded (ap2 RawCharacterStridedName.nameF s (rawData q ordinal a b tpos tneg den Rclock))
      (two+num 32*(two*q*(num 3*R+num 5))+(q*V)*num 4) one := by
  let I := RawCharacterStridedName.stage s q Rclock (num 16)
  let t := num 16*I
  let M := dyadic t
  let p := cutoffClock q t
  let K := RawCharacterWeightPrecision.weightClock q t
  unfold RawCharacterStridedName.source at hRaw
  ipra_rcases hRaw as ⟨hq, ho, ha, hab', hD, _⟩
  have hI : Γ ⊢[PRAAx] le I t := by
    dsimp only [t]
    ipra_le!
  have hS : Γ ⊢[PRAAx] le s I := le_add_right _ _
  have h26 : Γ ⊢[PRAAx] le (num 26) t := by ipra_le! with [hs, hS, hI]
  have h2 : Γ ⊢[PRAAx] le two t := by ipra_le! with [h26]
  have hVt : Γ ⊢[PRAAx] le V t := by
    dsimp only [I, t, RawCharacterStridedName.stage, RawCharacterStridedName.reserve]
    ipra_le! with [hVs]
  have htM : Γ ⊢[PRAAx] le t M := le_congr (.eqRefl _) (one_mul M)
    (RawCharacterCofinalTail.cutoff_cofinal one t (le_refl one))
  have hp : Γ ⊢[PRAAx] le (num 26) p := by
    unfold p cutoffClock
    ipra_le! with [h26]
  ipra_rcases raw_clock_room q t h2 as ⟨c1, c2⟩
  have hab : Γ ⊢[PRAAx] le b (num 32*a) := by ipra_le! with [hab']
  have cap := raw_finite_cap M V q ordinal p K p a b tpos tneg den R (num 32) hq ho hp hV (le_trans hVt htM)
    ha hab hD (Common.one_le_succ (num 31)) hPhase hStart c1 c2
  exact bound_congr (RawCharacterStridedName.sample_at s q ordinal a b tpos tneg den Rclock (num 16)).eqSymm
    (.eqRefl _) (.eqRefl _) cap

theorem strided_cap (q ordinal a b tpos tneg den R V s : PTm n)
    (hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R (num 16))
    (hs : Γ ⊢[PRAAx] le (num 26) s) (hV : Γ ⊢[PRAAx] le one V)
    (hVs : Γ ⊢[PRAAx] le V (s+R)) (hStart : Γ ⊢[PRAAx] le R (q*V)) :
    Γ ⊢[PRAAx] bounded (ap2 RawCharacterStridedName.nameF s (rawData q ordinal a b tpos tneg den R))
      (two+num 32*(two*q*(num 3*R+num 5))+(q*V)*num 4) one :=
  strided_cap_of_phase_bound q ordinal a b tpos tneg den R R V s hRaw hRaw.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hs hV hVs hStart

private def chartBudget (q J : PTm n) : PTm n := num 200*q*(J+num 8)*(J+num 8)
private def scorerBudget (q J : PTm n) : PTm n := monus (chartBudget q J) one

ipra_subst chartBudget [PTm.subst_num]
ipra_subst scorerBudget [one,PTm.subst_succ,PTm.subst_zero]

/-- The scheduled source value has the required circle reserve on an
arbitrary unit chart query. The underlying raw sample is the actual name. -/
theorem bin_scorer_cap_at (q ordinal J j k w : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHorner.evaluate (sourceTable q ordinal J k) (binAtPoint J j w top))
      (scorerBudget q j) one := by
  let V := j+num 8
  let R := j+num 5
  let Rclock := J+num 5
  let a := queryRe w
  let b := queryDen w
  let p := queryPos j w top
  let t := queryNeg j w top
  let s : PTm n := num 26
  let prec : PTm n := two
  let B := num 200*q*V
  ipra_rcases bin_query_guards J j w top hw as ⟨hD, hLeft', e, hCoord, _⟩
  have hLeft : Γ ⊢[PRAAx] le b ((two*num 16)*a) := by ipra_le! with [hLeft']
  have phase := phase_bound_from_coordinate a b p t R hD hCoord
  have hRclock : Γ ⊢[PRAAx] le R Rclock := add_le_add_right (num 5) hj
  have hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b p t b Rclock (num 16) :=
    .andI hq (.andI ho (.andI hD (.andI hLeft (.andI hD
      (.andI (bounded_radius_mono_one hRclock phase) (Common.one_le_succ (num 15)))))))
  have hInner := bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (bin_query_inside J j w top hj hw)
  have hClock : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock prec) (succ k) := by
    unfold RetainedTaylorEvaluationName.clock prec
    ipra_le! with [hk]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos
  have hVs : Γ ⊢[PRAAx] le V (s+R) := by
    dsimp only [V, s, R]
    ipra_le!
  have hStart : Γ ⊢[PRAAx] le R (q*V) := by
    dsimp only [V, R]
    ipra_le! with [mul_le_mul_right (j+num 8) hq]
  have raw := strided_cap_of_phase_bound q ordinal a b p t b R Rclock V s hRaw phase (le_refl s) hV
    (by ipra_le! with [hVs, hRclock]) hStart
  have pay : Γ ⊢[PRAAx] le (two+num 32*(two*q*(num 3*R+num 5))+(q*V)*num 4) B := by
    dsimp only [B, V, R]
    ipra_le! with [hq]
  have hDist := scorer_against_raw_at q ordinal J k (binAtPoint J j w top) prec s a b p t b Rclock
    (.andI hRaw hInner) e (by ipra_le! : Γ ⊢[PRAAx] le two (num 26)) hClock
  have hd : Γ ⊢[PRAAx] le (num 3) (unit prec) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
  have closeOne := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (unit_positive prec) (le_refl one) (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm hd) hDist
  have source := norm_from_distance_same (le_refl one) closeOne (bounded_radius_mono_one pay raw)
  have hBig : Γ ⊢[PRAAx] le two B := by
    dsimp only [B, V]
    ipra_le! with [mul_le_mul_right (j+num 8) hq]
  have hV2 : Γ ⊢[PRAAx] le two V := by
    dsimp only [V]
    ipra_le!
  have large : Γ ⊢[PRAAx] le (one+B+one) (chartBudget q j) := by
    change Γ ⊢[PRAAx] le (one+B+one) (B*V)
    ipra_le! with [hBig, mul_le_mul_left B hV2]
  have paySplit : Γ ⊢[PRAAx] le (one+B) (scorerBudget q j) := by
    unfold scorerBudget
    have hge := le_trans (le_add_left one (one+B)) large
    ipra_le! with [large, eq_add_of_le hge]
  exact bounded_radius_mono_one paySplit source

theorem scorer_cap_at (q ordinal J k w : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHorner.evaluate (sourceTable q ordinal J k) (atPoint J w top))
      (scorerBudget q J) one :=
  bin_scorer_cap_at q ordinal J J k w top (le_refl J) hq ho hk hw

theorem bin_scorer_circle_cap (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] binScorerCircleCap q ordinal J j k (scorerBudget q j) top := by
  ipra_enter [hin] with [ho' := ho, hk' := hk] using [subst_lt, subst_count, subst_le, PTm.subst_num]
  let s (v : PTm n) := Syn.shift v
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  have hUnit := unit_bounded w (Prf.hyp0 : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one).andE₂
  simpa only [Δ,w,s,Syn.shift,subst_sourceTable,subst_scorerBudget] using
    bin_scorer_cap_at (s q) (s ordinal) (s J) (s j) (s k) w top (Order.shift_le hj).wk
      (Order.shift_one_le hq).wk ho' hk' hUnit

theorem scorer_circle_cap (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] scorerCircleCap q ordinal J k (scorerBudget q J) top :=
  bin_scorer_circle_cap q ordinal J J k top (le_refl J) hq ho hk

/-- The returned nonprincipal split has the prescribed original cap on
either signed disk, with its chart and split clocks unchanged. -/
theorem actual_bin_circle_cap (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] unitCircleCap (nonprincipalBinChart (sndT A) q (fstT A) J j k top)
      (num 200*q*(j+num 8)*(j+num 8)) := by
  intro A
  let P := nonprincipalBinChart (sndT A) q (fstT A) J j k top
  let T := one+scorerBudget q j
  let M := chartBudget q j
  have hM : Γ ⊢[PRAAx] le one M := by
    unfold M chartBudget
    ipra_pos with [hq]
  have e : Γ ⊢[PRAAx] T ≐ M := (eq_add_of_le hM).eqSymm
  have bound := bin_split_circle_cap q ordinal J j k (scorerBudget q j) top hj hq ho hk
    (bin_scorer_circle_cap q ordinal J j k top hj hq ho hk)
  let target : Fm PTm 2 := unitCircleCap (var 0) (var 1)
  have trans : Γ ⊢[PRAAx] target.subst ![P,M] := by
    refine Prf.eqSubst target ![P,T] ![P,M] ?_ ?_
    · intro i
      fin_cases i
      · exact .eqRefl _
      · exact e
    · simpa only [target,subst_unitCircleCap,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using bound
  simpa only [target,P,M,chartBudget,subst_unitCircleCap,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using trans

theorem actual_circle_cap (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] unitCircleCap (nonprincipalChart (sndT A) q (fstT A) J k top)
      (num 200*q*(J+num 8)*(J+num 8)) :=
  actual_bin_circle_cap q ordinal J J k top (le_refl J) hq ho hk

/-- The original norm conditions on any local signed bin, with the
returned nonprincipal split still taken at the full report height. -/
theorem actual_bin_norm_bounds (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] normBounds q j (nonprincipalBinChart (sndT A) q (fstT A) J j k top) :=
  .andI (actual_bin_circle_cap q ordinal J j k top hj hq ho hk)
    (bin_center_lower q ordinal J j k top hj hq ho hk)

/-- The original radius and height search succeeds for every generated
nonprincipal factor at the retained precision. -/
theorem actual_nonprincipal_mark (q ordinal J k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    let R := roots (sndT A) q (fstT A) J k
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  prescribed_nonprincipal_mark q ordinal J k hq ho hk
    (actual_circle_cap q ordinal J k true hq ho hk) (actual_circle_cap q ordinal J k false hq ho hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalCircleCap
