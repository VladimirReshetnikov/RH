import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonOriginCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightScheduledGridCap
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.BinderTactics

/-! The actual modulus-one detector uses the exact ordinary coefficients.
They satisfy the right-grid radius and the short origin cut directly. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLiteralRightGrid

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCommonChartMesh (rightMesh)
open TwistThetaCommonOriginCut (origin_prefix_bound)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (subst_thetaSum)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightGridCap (grid_bound)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (gridBody gridData originGrid)
open TwistThetaRightPhase (gridPhase)
open TwistThetaRightScheduledGridCap (grid_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A unit coefficient also fits the radius used by the inverse-square grid cap. -/
theorem radius_from_unit_amplitudes (f : PTm 2) (C x : PTm n)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f C x) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift C) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) (num 8) (num 7)) := by
  ipra_enter [hi] with [amp] using [subst_unitAmplitudes]
  have unit := amplitude_at f (Syn.shift C) (Syn.shift x) (var 0) amp hi
  ipra_radius_mono unit

/-- Both ordinary coefficient programs have norm at most four on the full
right grid, using the shared inverse-square column majorant. -/
theorem literal_grid_caps (H C E T K D N d p z r w B : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hN : Γ ⊢[PRAAx] le one N)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hH : Γ ⊢[PRAAx] le (E*fineStart C (rightMesh T K D N)) H) :
    let V := E*fineStart C (rightMesh T K D N)
    let y := TwistThetaRightPhase.gridData r w B V
    Γ ⊢[PRAAx] bounded (originGrid plainBody gridPhase H C d V one p zero z y) (num 4) one ⋏
      bounded (originGrid mobiusBody gridPhase H C d V one p zero z y) (num 4) one := by
  intro V y
  have cols := grid_columns H C E T K D N one p z r w B hE hT hK hN hB (le_refl one) hw hH
  have fp := radius_from_unit_amplitudes (Γ := Γ) plainBody C zero (plain_unit_amplitudes C zero)
  have fm := radius_from_unit_amplitudes (Γ := Γ) mobiusBody C zero (mobius_unit_amplitudes C zero)
  exact .andI (grid_bound plainBody H C d V one p zero z y hC fp cols)
    (grid_bound mobiusBody H C d V one p zero z y hC fm cols)

/-- Removing a short initial prefix costs exactly the available 3/T bound
for any unit-coefficient row program. -/
theorem unit_short_cut_error (f phase : PTm 2) (S H L N d T j p x z y : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le one H) (short : Γ ⊢[PRAAx] le S H)
    (hj : Γ ⊢[PRAAx] le j one) (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase H y) :
    Γ ⊢[PRAAx] distanceBounded (originGrid f phase (S+L) N d (T*H) j p x z y)
      (mollifierGrid f phase S L N d (T*H) j p x z y) (num 3) T := by
  let V := T*H
  let rows := gridBody f phase
  let args := gridData N d V j p x z y
  let tail := sum (offB rows) L (pairT S args)
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hT hH
  have cut : Γ ⊢[PRAAx] bounded (originGrid f phase S N d V j p x z y) (num 3) T := by
    apply origin_prefix_bound f phase S H N d T j p x z y (num 3) hT hH short phases
    ipra_enter [_hi] with [hN,hV,hj,amp] using [V,subst_thetaSum,subst_unitAmplitudes]
    ipra_scope i sh Δ shifting [N,d,T,H,j,p,x,z]
    exact theta_origin_bound f N' d' (succ i) (T'*H') j' p' x' z' hN
      (Common.one_le_succ i) hV hj amp
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) rows S L args
  have ordered := split.eqTrans (qadd_commutative (sum rows S args) tail)
  have cancel := (qsub_congr ordered (.eqRefl tail)).eqTrans
    (qadd_sub_cancel tail (sum rows S args) (sum_canonical rows S args))
  exact bound_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) cut

/-- Removing a short initial prefix costs exactly the available 3/T bound
for the ordinary unit-coefficient Möbius rows. -/
theorem literal_mobius_short_cut_error (phase : PTm 2) (S H L N d T p z y : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le one H) (short : Γ ⊢[PRAAx] le S H)
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase H y) :
    Γ ⊢[PRAAx] distanceBounded (originGrid mobiusBody phase (S+L) N d (T*H) one p zero z y)
      (mollifierGrid mobiusBody phase S L N d (T*H) one p zero z y) (num 3) T :=
  unit_short_cut_error mobiusBody phase S H L N d T one p zero z y hN hT hH short (le_refl one)
    (mobius_unit_amplitudes N zero) phases

/-- The literal ordinary cut uses the same completed-L grid and Gamma
square as the full product comparison. -/
theorem literal_right_suffix_sharp (S K H C d T r z B w G : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hB : Γ ⊢[PRAAx] le one B) (short : Γ ⊢[PRAAx] le S K)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    let V := T*K
    let y := TwistThetaRightPhase.gridData r w B V
    let F := originGrid plainBody gridPhase (S+H) C d V one r zero z y
    let full := originGrid mobiusBody gridPhase (S+H) C d V one r zero z y
    let tail := mollifierGrid mobiusBody gridPhase S H C d V one r zero z y
    (Γ ⊢[PRAAx] bounded F (num 4) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F full) (qmul G G) (num 9) T) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F tail) (qmul G G) (num 21) T) := by
  intro V y F full tail cap comparison
  have phases := TwistThetaRightPhase.grid_phase_units r w B V K hB (positive_product _ _ hT hK) hw
  have cut := literal_mobius_short_cut_error gridPhase S K H C d T r z y hC hT hK short phases
  have moved := distance_mul_left (le_refl one) hT cap cut
  have scaled := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 4*num 3 ≐ num 12)
    (one_mul T) moved
  have towardFull := distance_symmetric _ _ _ _ hT scaled
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hT towardFull comparison)

/-- The literal ordinary cut uses the same completed-L grid and Gamma
square as the full product comparison. -/
theorem literal_right_suffix (S K H C d T r z B w G : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hB : Γ ⊢[PRAAx] le one B) (short : Γ ⊢[PRAAx] le S K)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    let V := T*K
    let y := TwistThetaRightPhase.gridData r w B V
    let F := originGrid plainBody gridPhase (S+H) C d V one r zero z y
    let full := originGrid mobiusBody gridPhase (S+H) C d V one r zero z y
    let tail := mollifierGrid mobiusBody gridPhase S H C d V one r zero z y
    (Γ ⊢[PRAAx] bounded F (num 4) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F full) (qmul G G) (num 9) T) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F tail) (qmul G G) (num 25) T) := by
  intro V y F full tail cap comparison
  have exactCut := literal_right_suffix_sharp S K H C d T r z B w G hC hT hK hB short hw cap comparison
  ipra_radius_mono exactCut

#print axioms literal_right_suffix_sharp
#print axioms literal_grid_caps
#print axioms unit_short_cut_error
#print axioms literal_right_suffix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLiteralRightGrid
