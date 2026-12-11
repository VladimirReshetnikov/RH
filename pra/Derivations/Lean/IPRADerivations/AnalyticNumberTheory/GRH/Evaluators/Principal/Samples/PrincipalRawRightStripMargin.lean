import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSharedObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! A uniform rational lower bound for the literal pole-corrected
principal prefix in the closed half-plane with real part at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawRightStripMargin

open_ipra
open LeanProofs.IPRA.Analysis
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData)
open CorrectedCharacterWeightedTail (body)
open ComplexQuarticVariation (weight weightedPhase weight_bound)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalLowerPerturbation (lower_near_unit)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric
  (bounded distanceBounded qsub squaredTolerance comparison_of_cleared squared_tolerance_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left qone)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open PrincipalTaylorCommonHead (unitSample unitTable subst_unitTable unit_table_at)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (boundaryValue mean_bounded)
open PrincipalTaylorSharedObservation (rawCorrected)
open RawCharacterRightStripTail (phase_bound square_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_bound (K p a b tpos tneg den N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 65) (num 64*(N*N)) := by
  have hP : Γ ⊢[PRAAx] le one (N*N) := by ipra_pos [hN]
  have hW : Γ ⊢[PRAAx] bounded (weight K a b N) one (N*N) := by
    ipra_radius_mono (weight_bound K a b N)
      with [Common.pw_two (Γ := Γ) N, square_weight K a b N hb ha hN, hN, unit_positive (Γ := Γ) K]
  ipra_radius_mono (bounded_product _ _ _ _ _ _ hP (by ipra_pos) hW (phase_bound p N tpos tneg den hN hd hp))
    with [hN]

private theorem row_readback (q K p a b tpos tneg den i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 body i (tableData (unitTable q) q K p a b tpos tneg den) ≐
      qmul (unitSample q (succ i)) (weightedPhase K p a b tpos tneg den (succ i)) :=
  (body_at (unitTable q) q K p a b tpos tneg den i).eqTrans (qmul_congr (unit_table_at q (succ i) hq) (.eqRefl _))

private theorem row_bound (q K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (inst2 body i (tableData (unitTable q) q K p a b tpos tneg den))
      (num 65) (num 64*(succ i*succ i)) := by
  have hN : Γ ⊢[PRAAx] le one (succ i) := by ipra_pos
  have hu : Γ ⊢[PRAAx] bounded (unitSample q (succ i)) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  ipra_bound_congr (bounded_product_one_left (by ipra_pos) hu
    (weighted_bound K p a b tpos tneg den (succ i) hN hp hb ha hd))
    with [row_readback q K p a b tpos tneg den i hq]

private theorem first_row (q K p a b tpos tneg den : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 body zero (tableData (unitTable q) q K p a b tpos tneg den) ≐ qone := by
  have read : Γ ⊢[PRAAx] unitSample q one ≐ qone :=
    radius_congr (eqb_of_eq (AnalyticNumberTheory.PowerResidue.gcd_one_left (Γ := Γ) q)) (.eqRefl _)
  exact (row_readback q K p a b tpos tneg den zero hq).eqTrans
    ((qmul_congr read (ChangedLevelPrimeIdentity.weighted_phase_one K p a b tpos tneg den)).eqTrans
      (qmul_one_right _ qone_canonical))

private theorem suffix_bound (q K p a b tpos tneg den L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    let x := tableData (unitTable q) q K p a b tpos tneg den
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT two x)) (num 65) (num 64*two) := by
  let x := tableData (unitTable q) q K p a b tpos tneg den
  refine tail_bound (offB body) two L (num 65) (num 64) (pairT two x) Common.one_le_two
    (Common.one_le_succ (num 63)) (.allI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let x' := tableData (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift
  have ha' : Δ ⊢[PRAAx] le (two*sh b) (sh a) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using ha.shift
  have row := row_bound (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    (two+i) (Common.pos_shift hq) hp' (Order.shift_one_le hb) ha' (Order.shift_one_le hd)
  simpa only [rows,Δ,sh,Syn.shift,i,x,x',subst_tableData,subst_unitTable,subst_pairT,two,one,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    bound_congr (offset_at (Γ := Δ) body two i x').eqSymm (.eqRefl _) (.eqRefl _) row

/-- The literal coprime-bit prefix remains close to the exact first
term at all positive moduli and all cutoffs containing two terms. -/
theorem head_near_one_sharp (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (rawHead N q K p a b tpos tneg den) qone (num 49) (num 64) := by
  let x := tableData (unitTable q) q K p a b tpos tneg den
  let L := monus N two
  let U := sum body one x
  let V := sum body two x
  let W := sum body (two+L) x
  let Y := sum (offB body) L (pairT two x)
  have qpos := Common.pos_of_one_le hq
  have first : Γ ⊢[PRAAx] U ≐ qone :=
    GaussianRationalFiniteSum.sum_singleton body x (first_row q K p a b tpos tneg den qpos) qone_canonical
  have read : Γ ⊢[PRAAx] qsub W V ≐ Y :=
    (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body two L x) (.eqRefl V)).eqTrans
      (qadd_sub_cancel V Y (sum_canonical _ _ _))
  have tail : Γ ⊢[PRAAx] distanceBounded W V (num 65) (num 64*two) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (suffix_bound q K p a b tpos tneg den L qpos hp hb ha hd)
  let v₂ := inst2 body one x
  have hcan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical v₂ :=
    GaussianRationalHorner.canonical_congr (row_readback q K p a b tpos tneg den one qpos)
      (qmul_canonical (unitSample q two) (weightedPhase K p a b tpos tneg den two))
  have read₂ : Γ ⊢[PRAAx] qsub V U ≐ v₂ :=
    (qsub_congr (GaussianRationalFiniteSum.sum_succ body one x) (.eqRefl U)).eqTrans (qadd_sub_cancel U v₂ hcan)
  have second : Γ ⊢[PRAAx] distanceBounded V U (num 65) (num 256) :=
    bound_congr read₂.eqSymm (.eqRefl _) (by ipra_ring)
      (row_bound q K p a b tpos tneg den one qpos hp hb ha hd)
  ipra_metric_chain [GaussianRationalFiniteSum.sum_index_congr body (eq_add_of_le hN) (.eqRefl x), tail, second, first]

theorem head_near_one (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (rawHead N q K p a b tpos tneg den) qone (num 13) (num 16) := by
  ipra_radius_mono (head_near_one_sharp N q K p a b tpos tneg den hq hN hp hb ha hd)

/-- The literal pole correction decays with the original prefix cutoff. -/
theorem boundary_decay (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (boundaryValue q N (weightedPhase K p a b tpos tneg den N)) (num 65) (num 64*N) := by
  have hD : Γ ⊢[PRAAx] le one (num 64*(N*N)) := by ipra_pos [hN]
  have scaled := bounded_product _ _ _ _ _ _ (le_refl one) hD (radius_bounded N one (le_refl one))
    (weighted_bound K p a b tpos tneg den N hN hp hb ha hd)
  ipra_radius_mono (bounded_product_one_left (by ipra_pos [hD]) (mean_bounded q hq) scaled) with [hN]

/-- At the minimum report cutoff, the literal pole correction is at most one sixteenth. -/
theorem boundary_bound (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 17) N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (boundaryValue q N (weightedPhase K p a b tpos tneg den N)) one (num 16) := by
  ipra_radius_mono (boundary_decay N q K p a b tpos tneg den hq (by ipra_le! with [hN]) hp hb ha hd) with [hN]

/-- A unit lower bound for the physical pole multiplier gives a
uniform eleven-sixty-fourths margin on the literal corrected prefix. -/
theorem corrected_lower_sharp (N q K p a b tpos tneg den A z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 17) N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den)
    (hshift : Γ ⊢[PRAAx] lower (qadd (radiusPoint (monus A one) one) z) one one) :
    Γ ⊢[PRAAx] lower (rawCorrected N q K p a b tpos tneg den A z) (num 11) (num 64) := by
  let W := rawHead N q K p a b tpos tneg den
  let u := radiusPoint (monus A one) one
  let M := qadd u z
  let P := qmul M W
  let B := boundaryValue q N (weightedPhase K p a b tpos tneg den N)
  let T := rawCorrected N q K p a b tpos tneg den A z
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_pos
  have htwo : Γ ⊢[PRAAx] le two N := by ipra_le! with [hN]
  have head := lower_near_unit W (num 49) (num 64) h64 (by ipra_le!)
    (head_near_one_sharp N q K p a b tpos tneg den hq htwo hp hb ha hd)
  have hW : Γ ⊢[PRAAx] lower W (num 11+num 4) (num 64) :=
    lower_congr (.eqRefl _) (Common.monus_of_eq (by ipra_ring)) (.eqRefl _) head
  have hpole : Γ ⊢[PRAAx] lower P (num 11+num 4) (num 64) :=
    lower_congr (.eqRefl _) (one_mul _) (one_mul _) (product_lower M W _ _ _ _ (le_refl one) h64 hshift hW)
  have distrib : Γ ⊢[PRAAx] P ≐ qadd (qmul u W) (qmul z W) :=
    (qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
  have read : Γ ⊢[PRAAx] qsub T P ≐ B :=
    (qsub_congr (.eqRefl _) distrib).eqTrans (qadd_sub_cancel _ _ (qmul_canonical _ _))
  have close : Γ ⊢[PRAAx] distanceBounded T P one (num 16) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (boundary_bound N q K p a b tpos tneg den hq hN hp hb ha hd)
  exact lower_after_error P T (num 11) (num 4) (num 64) (by ipra_pos) h64 hpole (by ipra_radius_mono close)

theorem lower_of_sharp_right_margin (r : PTm n) (h : Γ ⊢[PRAAx] lower r (num 11) (num 64)) :
    Γ ⊢[PRAAx] lower r two (num 16) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := by ipra_pos
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_pos
  have compare : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (squaredTolerance two (num 16)) (squaredTolerance (num 11) (num 64)) :=
    comparison_of_cleared _ _ _ _ _ _ (by ipra_pos) (by ipra_pos)
      (squared_tolerance_represents two (num 16) h16) (squared_tolerance_represents (num 11) (num 64) h64)
      (by ipra_le!)
  exact RationalArgmin.transitive compare h

theorem corrected_lower (N q K p a b tpos tneg den A z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 17) N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den)
    (hshift : Γ ⊢[PRAAx] lower (qadd (radiusPoint (monus A one) one) z) one one) :
    Γ ⊢[PRAAx] lower (rawCorrected N q K p a b tpos tneg den A z) two (num 16) :=
  lower_of_sharp_right_margin _ (corrected_lower_sharp N q K p a b tpos tneg den A z hq hN hp hb ha hd hshift)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawRightStripMargin
