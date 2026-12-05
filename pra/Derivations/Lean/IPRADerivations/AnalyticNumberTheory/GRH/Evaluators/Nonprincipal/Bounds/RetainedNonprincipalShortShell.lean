import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalPrefixBounds

/-! # Adjacent aligned cutoffs of the original nonprincipal evaluator -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalShortShell

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMeanZeroTable (correctedTable corrected_cycle_zero rowBody)
open ComplexQuarticShellTail (monotoneDropRows rootData root_at_zero)
open ComplexQuarticVariation (weight_relative_decay)
open CorrectedCharacterScheduledTail (rawFiniteValue correctionDenominator correction_denominator_positive
  literal_corrected_raw_cutoff_distance)
open CorrectedCharacterWeightedTail (characterBody weightBody data finiteValue weight_at cutoff_difference
  character_window)
open GaussianAbelVariation (weightDifference zero_boundary_scaled_bound bandScale bandAllowance bandDen
  subst_bandScale subst_bandAllowance subst_bandDen bandDen_positive weighted_phase_drop_row)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_same)
open GaussianPeriodicSums (whole_window_zero)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (block count)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)
open RetainedNonprincipalPrefixBounds (character_prefix_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original corrected evaluator on an aligned short shell uses the actual
starting index in the phase denominator and pays the shorter cyclic arc. -/
theorem corrected_short_shell (start L q ordinal u K p a b tpos tneg den R d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hL : Γ ⊢[PRAAx] le (q*L) start) (hP : Γ ⊢[PRAAx] le start (unit p)) :
    let A := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded (finiteValue (start+q*L) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (finiteValue start (sndT A) q (fstT A) c K p a b tpos tneg den)
      ((quo q two*num 33)*(num 3*R+num 5)) (num 32*unit t) := by
  intro A c
  let N := q*L
  let C := sndT A
  let h := fstT A
  let x := pairT start (data C q h c K p a b tpos tneg den)
  let y := rootData start K a b
  let cap := quo q two*num 33
  let D := bandDen K p start t
  have startPos := le_trans (unit_positive _) ht
  have denPos := bandDen_positive K p start t startPos
  have h32 : Γ ⊢[PRAAx] le one (num 32) := Common.one_le_succ (num 31)
  have hZero := (character_window (Γ := Γ) start N C q h c K p a b tpos tneg den).eqTrans
    (whole_window_zero rowBody (succ start) L q (correctedTable C q h c) hq (corrected_cycle_zero C q h c hq))
  have drops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference (offB weightBody)) (offB rwG)
      N x y (bandScale p start t) (bandAllowance K p R start) D := by
    refine .allI (.impI ?_)
    let s (v : PTm n) := Syn.shift v
    let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
    have ab' : Δ ⊢[PRAAx] le (s b) (s d*s a) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hab.shift.wk
    have R' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (s tpos) (s tneg) (s den)) (s R) one := by
      simpa only [Δ,s,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded,ComplexPhase.subst_coefficient,
        one,PTm.subst_succ,PTm.subst_zero] using hR.shift.wk
    have t' : Δ ⊢[PRAAx] le (unit (s d*s t)) (s start) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_unit,PTm.subst_mul] using ht.shift.wk
    simpa only [monotoneDropRows,Δ,s,x,y,D,Syn.shift,subst_pairT,CorrectedCharacterWeightedTail.subst_data,
      ComplexQuarticShellTail.subst_rootData,subst_bandScale,subst_bandAllowance,subst_bandDen] using
      weighted_phase_drop_row (offB weightBody)
        (pairT (s start) (data (s C) (s q) (s h) (s c) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)))
        (s start) (var 0) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s R) (s d) (s t) (s start)
        (Order.shift_one_le hb).wk ab' (Order.shift_one_le hd).wk R' (Order.shift_le hRs).wk t'
        (le_trans (unit_positive _) t') (le_refl _)
        (weight_at (s start) (var 0) (s C) (s q) (s h) (s c) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den))
        (weight_at (s start) (succ (var 0)) (s C) (s q) (s h) (s c) (s K) (s p) (s a) (s b)
          (s tpos) (s tneg) (s den))
  have hWeighted := zero_boundary_scaled_bound (offB characterBody) (offB weightBody) (offB rwG)
    N x y cap (num 32) (bandScale p start t) (bandAllowance K p R start) D h32 denPos hZero
    (character_prefix_radius start N q ordinal u K p a b tpos tneg den hq ho hu) drops
  have rootBound := le_congr (.eqRefl _) (root_at_zero (Γ := Γ) start K a b)
    (Common.monus_le_self (inst2 (offB rwG) zero y) (inst2 (offB rwG) N y))
  have den32 := positive_product _ _ h32 denPos
  have hDrop := bounded_radius_mono_same den32 (add_le_add_right (N*(cap*bandAllowance K p R start))
    (mul_le_mul_left (cap*bandScale p start t) rootBound)) hWeighted
  have hW := weight_relative_decay K a b (succ start) d t hb hab (le_trans ht (le_succ_self _))
  have hNV := le_trans hL hP
  refine bounded_radius_mono _ _ _ _ _ den32 (positive_product _ _ h32 (unit_positive t)) ?_
    (bound_congr (cutoff_difference start N (data C q h c K p a b tpos tneg den)).eqSymm
      (.eqRefl _) (.eqRefl _) hDrop)
  let scalar := fun u => Groth.ι (IPRA.Q.mk Γ u)
  ipra_le 96*scalar cap*scalar (unit t)*scalar start*scalar (unit p)*sl hW +
    96*scalar cap*scalar (unit K)*scalar R*scalar (unit p)*scalar (unit t)*sl hL +
    64*scalar cap*scalar (unit K)*scalar (unit t)*scalar start*sl hNV using
    dsimp only [bandScale,bandAllowance,bandDen,scalar,N,D,cap]
    ipra_simps
    ring

/-- Retiming the same two cutoff endpoints from the mean-zero table to the
literal raw table costs at most one dyadic unit when the cycle clock pays. -/
theorem raw_short_shell (start L q ordinal u K p a b tpos tneg den R d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hL : Γ ⊢[PRAAx] le (q*L) start) (hP : Γ ⊢[PRAAx] le start (unit p))
    (hClock : Γ ⊢[PRAAx] le ((num 3*(q*L))*unit t) (correctionDenominator q u)) :
    let A := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded (rawFiniteValue (start+q*L) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (rawFiniteValue start (sndT A) q (fstT A) c K p a b tpos tneg den)
      ((quo q two*num 33)*(num 3*R+num 5)+num 32) (num 32*unit t) := by
  intro A c
  let X := qsub (finiteValue (start+q*L) (sndT A) q (fstT A) c K p a b tpos tneg den)
    (finiteValue start (sndT A) q (fstT A) c K p a b tpos tneg den)
  let Y := qsub (rawFiniteValue (start+q*L) (sndT A) q (fstT A) c K p a b tpos tneg den)
    (rawFiniteValue start (sndT A) q (fstT A) c K p a b tpos tneg den)
  let E := num 32*unit t
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 31)) (unit_positive t)
  have hC := correction_denominator_positive q u hq
  have diff := literal_corrected_raw_cutoff_distance start (q*L) q ordinal u K p a b tpos tneg den hq ho hd
  have scale : Γ ⊢[PRAAx] num 32*((num 3*(q*L))*unit t) ≐ (num 3*(q*L))*E := by
    change Γ ⊢[PRAAx] _ ≐ (num 3*(q*L))*(num 32*unit t)
    ipra_ring
  have close : Γ ⊢[PRAAx] distanceBounded Y X (num 32) E :=
    distance_radius_mono _ _ _ _ _ _ hC hE
      (le_congr scale (.eqRefl _) (mul_le_mul_left (num 32) hClock))
      (distance_symmetric _ _ _ _ hC diff)
  have corrected := corrected_short_shell start L q ordinal u K p a b tpos tneg den R d t
    hq ho hu hb hab hd hR hRs ht hL hP
  change Γ ⊢[PRAAx] bounded Y ((quo q two*num 33)*(num 3*R+num 5)+num 32) E
  exact bound_congr (.eqRefl _) (add_comm _ _) (.eqRefl _)
    (GaussianRationalDistanceOrder.norm_from_distance_same hE close corrected)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalShortShell
