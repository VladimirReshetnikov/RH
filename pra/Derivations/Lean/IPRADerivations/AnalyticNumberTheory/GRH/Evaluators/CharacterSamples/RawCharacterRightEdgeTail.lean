import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail

/-! # Absolute decay of the original raw character terms at the right edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterRightEdgeTail

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GeneratedExponentTables (count)
open ChangedLevelPrimePrefix (source_row prefixData)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)
open RawCharacterRightStripTail (power_weight named_against_first_of_prefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fourth_power_weight (K a b N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (num 4*b) a)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw N (num 4)*rootWeight K a b N) (unit K) :=
  power_weight (num 4) K a b N hb ha hN

theorem raw_factor_bound (q ordinal c K p N a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (num 4*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (primeSample q ordinal c K p N a b tpos tneg den) (num 6) (pw N (num 4)) := by
  let C := sample q ordinal c N
  let P := weightedPhase K p a b tpos tneg den N
  have hR : Γ ⊢[PRAAx] le one (pw N (num 4)) := pw_one_le hN _
  have ch : Γ ⊢[PRAAx] bounded C two one :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 63)) (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (le_add_right (num 65) (num 63)))
      (LocalEulerScheduledUnit.sample_unit_reserve q ordinal c N hq ho hc)
  have phase : Γ ⊢[PRAAx] bounded P (num 3) (pw N (num 4)) :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) hR
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 3) (fourth_power_weight K a b N hb ha hN)))
      (weighted_phase_bound K p a b tpos tneg den N (.andI hN hd))
  exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul _)
    (bounded_product _ _ _ _ _ _ (le_refl one) hR ch phase)

open CorrectedCharacterWeightedTail (body)
open GaussianRationalFiniteProduct (offset_at)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open GaussianRationalFiniteSum (sum)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open ChangedLevelPrimePrefix (subst_prefixData)
open GeneratedExponentTables (subst_count)

theorem tail_after_two (q ordinal c K p L a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (num 4*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT two (prefixData q ordinal c K p a b tpos tneg den)))
      (num 6) (num 9*two) := by
  let x := prefixData q ordinal c K p a b tpos tneg den
  refine tail_bound (offB body) two L (num 6) (num 9) (pairT two x)
    (le_succ_self one) (Common.one_le_succ (num 8)) (.allI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let N := succ (two+i)
  have hg : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := Common.pos_shift hq
  have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift
  have hc' : Δ ⊢[PRAAx] le (num 552) (sh c) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hc.shift
  have hb' : Δ ⊢[PRAAx] le one (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hb.shift
  have ha' : Δ ⊢[PRAAx] le (num 4*sh b) (sh a) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_mul] using ha.shift
  have hd' : Δ ⊢[PRAAx] le one (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hd.shift
  have hN : Δ ⊢[PRAAx] le one N := Common.one_le_succ _
  have h3 : Δ ⊢[PRAAx] le (num 3) N :=
    le_congr (.eqRefl _) (by change Δ ⊢[PRAAx] num 3+i ≐ succ (two+i); ipra_ring) (le_add_right (num 3) i)
  have square : Δ ⊢[PRAAx] le (num 9) (N*N) :=
    le_congr (by ipra_ring) (.eqRefl _) (AnalyticNumberTheory.PhiLower.le_mul_mono h3 h3)
  have denom : Δ ⊢[PRAAx] le (num 9*(N*N)) (pw N (num 4)) :=
    le_congr (by ipra_ring) ((by ipra_ring : Δ ⊢[PRAAx] (N*N)*(N*N) ≐ N*N*N*N).eqTrans
      (pw_four_eq N).eqSymm) (mul_le_mul_left (N*N) square)
  have hD : Δ ⊢[PRAAx] le one (num 9*(N*N)) :=
    positive_product _ _ (Common.one_le_succ (num 8)) (positive_product _ _ hN hN)
  let x' := prefixData (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  have fold := (offset_at (Γ := Δ) body two i x').eqTrans
    (source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (two+i) hg)
  have b := raw_factor_bound (sh q) (sh ordinal) (sh c) (sh K) (sh p) N (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    hg ho' hc' hN hb' ha' hd'
  have close := bounded_radius_mono _ _ _ _ _ (pw_one_le hN _) hD (mul_le_mul_left (num 6) denom) b
  simpa only [rows,Δ,sh,Syn.shift,i,x,x',N,subst_prefixData,subst_pairT,two,one,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    bound_congr fold.eqSymm (.eqRefl _) (.eqRefl _) close


/-- Every raw prefix containing the first two terms lies within
seventeen twenty-fourths of its literal first term. -/
theorem prefix_against_first (q ordinal c K p L a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (num 4*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    let x := prefixData q ordinal c K p a b tpos tneg den
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded (sum body (two+L) x) (sum body one x)
      (num 17) (num 24) := by
  let x := prefixData q ordinal c K p a b tpos tneg den
  let u := sum body one x
  let v := sum body two x
  let w := sum body (two+L) x
  let Y := sum (offB body) L (pairT two x)
  let Z := primeSample q ordinal c K p two a b tpos tneg den
  have htail := tail_after_two q ordinal c K p L a b tpos tneg den hq ho hc hb ha hd
  have hsplit := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body two L x
  have tw := (GaussianRationalSyntheticDivision.qsub_congr hsplit (.eqRefl v)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel v Y (GaussianRationalFiniteSum.sum_canonical (offB body) L (pairT two x)))
  have ht : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded w v (num 6) (num 9*two) :=
    bound_congr tw.eqSymm (.eqRefl _) (.eqRefl _) htail
  have hs := raw_factor_bound q ordinal c K p two a b tpos tneg den hq ho hc (le_succ_self one) hb ha hd
  have hb₂ := (GaussianRationalFiniteSum.sum_succ (Γ := Γ) body one x).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl u) (source_row q ordinal c K p a b tpos tneg den one hq))
  have sec := (GaussianRationalSyntheticDivision.qsub_congr hb₂ (.eqRefl u)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel u Z (GaussianRationalHorner.qmul_canonical _ _))
  have hs₂ : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded v u (num 6) (pw two (num 4)) :=
    bound_congr sec.eqSymm (.eqRefl _) (.eqRefl _) hs
  have h24 : Γ ⊢[PRAAx] le one (num 24) := Common.one_le_succ (num 23)
  have t8 := distance_radius_mono w v (num 6) (num 9*two) (num 8) (num 24)
    (positive_product _ _ (Common.one_le_succ (num 8)) (le_succ_self one)) h24
    (le_of_eq_add (d := zero) (by ipra_ring)) ht
  have s9 := distance_radius_mono v u (num 6) (pw two (num 4)) (num 9) (num 24)
    (pw_one_le (le_succ_self one) _) h24
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) (pw_four_eq two).eqSymm)
      (le_of_eq_add (d := zero) (by ipra_ring))) hs₂
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same w v u _ _ _ h24 t8 s9)


/-- A sufficiently late original raw name observation has the same
uniform estimate relative to its literal first term. -/
theorem named_against_first (s q ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (ha : Γ ⊢[PRAAx] le (num 4*b) a) (hs : Γ ⊢[PRAAx] le (num 26) s) :
    let t := stride*RawCharacterStridedName.stage s q R stride
    let p := RawCharacterPrecision.cutoffClock q t
    let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
    let K := RawCharacterWeightPrecision.weightClock q t
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride))
      (primeSample q ordinal c K p one a b tpos tneg den) (num 17) (num 24) :=
  named_against_first_of_prefix s q ordinal a b tpos tneg den R stride two (num 17) (num 24) h hs
    (le_congr (.eqRefl _) (by ipra_ring) (le_add_right two two)) (fun hc _ =>
      prefix_against_first q ordinal _ _ _ _ a b tpos tneg den (Common.pos_of_one_le h.andE₁)
        h.andE₂.andE₁ hc h.andE₂.andE₂.andE₁ ha h.andE₂.andE₂.andE₂.andE₂.andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterRightEdgeTail
