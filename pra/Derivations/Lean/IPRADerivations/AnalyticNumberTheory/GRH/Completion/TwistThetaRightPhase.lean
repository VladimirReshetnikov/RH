import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAmplitudes
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedNonpositiveExponentialBound
import IPRADerivations.Analysis.Euler.Integration.GaussianEulerIntegrandName
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! Finite unit phases for the right-edge Mellin grid.
The phase at a positive time starts from the existing positive-time
power at parameter `1+it`. Contracting its observation pays a dyadic error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPhase

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re scale oneCode eval_re_code eval_im_code subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_represents subst_radiusPoint)
open GaussianEulerIntegrandName (powerExponentF powerExponentData powerRadius powerF powerData
  powerClock coefficient coefficient_represents power_exponent_at power_input subst_powerData)
open GaussianPositiveRationalLogarithm (sample sample_canonical sample_axis)
open GaussianRationalHorner (qmul qmul_represents canonical_unique ofGaussian_canonical scalar_congr
  represents_congr positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical qsub_represents)
open GaussianRationalReciprocal (bound_congr bounded_product qone qone_represents_scaled)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootAlgebra (equal_of_values equal_refl re_sub im_sub re_scale im_scale re_one im_one re_mul)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed native embed_represents canonical_axis_roundtrip)
open TwistThetaAmplitudes (unitAmplitudes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawPhase (p z B a b : PTm n) : PTm n := ap2 powerF p (powerData z B a b)

ipra_subst rawPhase [subst_powerData]

/-- Here z/B has real part one, so the exponent sampled by the
positive-time power has real part zero at every logarithm clock. -/
theorem exponent_nonpositive (p z B a b : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] ZT.eq (re z) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (ap2 powerExponentF p (powerExponentData z B a b))) (natCode zero) := by
  let k := powerClock p z B a b
  let l := sample k a b
  let L := RationalSupMetric.denominatorOf (fstT l)
  let c := GaussianRootAlgebra.sub z (scale B oneCode)
  have hL : Γ ⊢[PRAAx] le one L := RationalArgmin.denominator_positive _
  have ell := canonical_axis_roundtrip l (sample_canonical (Γ := Γ) k a b) (sample_axis k a b)
  have lr := represents_congr ell (equal_refl _) (.eqRefl _) (embed_represents (fstT l))
  have prod := qmul_represents _ _ _ _ B L hB hL (coefficient_represents z B hB) lr
  have reZero : ZT.toZ Γ (re c) = 0 := by
    simp only [c, re_sub, re_scale, re_one, ZT.toZ_eq hz, ZT.toZ_ofNat, mul_one, sub_self]
  have numeratorZero : Γ ⊢[PRAAx] ZT.eq
      (re (ComplexLogarithmRemainder.mul c (native (RationalSupMetric.numeratorOf (fstT l)))))
      (ZT.ofNat zero) := by
    apply ZT.derive
    simp [re_mul, reZero, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero]
  have read := scalar_congr (congrFst (power_exponent_at p z B a b)).eqSymm
    numeratorZero (.eqRefl _) prod.andE₁
  exact RationalArithmetic.order_of_representations _ _ _ _ _ _ read (natCode_represents zero)
    (positive_product _ _ hB hL) (le_refl one) (zle_of_toZ zero (by simp [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero]))

theorem raw_phase_bound (p z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (hz : Γ ⊢[PRAAx] ZT.eq (re z) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (rawPhase p z B a b) (unit p+num 8) (unit p) :=
  GaussianNamedNonpositiveExponentialBound.named_bound_at powerExponentF
    (powerRadius z B a b) (powerExponentData z B a b) p (power_input z B a b hs)
    (exponent_nonpositive _ z B a b hs.andE₁ hz)

def phase (p z B a b : PTm n) : PTm n :=
  qmul (rawPhase p z B a b) (radiusPoint (unit p) (unit p+num 8))

ipra_subst phase [subst_rawPhase, subst_radiusPoint, subst_unit]

private theorem contraction_radius (U : PTm n) :
    Γ ⊢[PRAAx] distanceBounded qone (radiusPoint U (U+num 8)) (num 8) (U+num 8) := by
  let D := U+num 8
  let w := radiusPoint U D
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos using [D]
  have repr := qsub_represents qone w _ _ D hD (qone_represents_scaled D) (radius_represents U D hD)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (scale D oneCode) (radiusNumerator U)) (radiusNumerator (num 8)) := by
    apply equal_of_values
    · simp only [D, re_sub, re_scale, re_one, radiusNumerator, eval_re_code, ZT.toZ_ofNat,
        Q.mk_add, map_add, mul_one, add_sub_cancel_left]
    · simp [im_sub, im_scale, im_one, radiusNumerator, eval_im_code, ZT.toZ_ofNat, Q.mk_zero]
  have read : Γ ⊢[PRAAx] qsub qone w ≐ radiusPoint (num 8) D :=
    canonical_unique _ _ _ D (qsub_canonical _ _) (ofGaussian_canonical _ _ hD) hD
      (represents_congr (.eqRefl _) e (.eqRefl _) repr) (radius_represents _ _ hD)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded (num 8) D hD)

/-- The normalized finite phase stays in the unit disk and differs from
the existing complex-power observation by at most `8/2^p`. -/
theorem phase_bounds_of_raw_bound (p z B a b : PTm n)
    (h : Γ ⊢[PRAAx] bounded (rawPhase p z B a b) (unit p+num 8) (unit p)) :
    Γ ⊢[PRAAx] bounded (phase p z B a b) one one ⋏
      distanceBounded (rawPhase p z B a b) (phase p z B a b) (num 8) (unit p) := by
  let U := unit p
  let D := U+num 8
  let v := rawPhase p z B a b
  let w := radiusPoint U D
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos using [D]
  have hUD : Γ ⊢[PRAAx] le one (U*D) := positive_product _ _ hU hD
  have prod := bounded_product v w D U U D hU hD h (radius_bounded U D hD)
  have pay : Γ ⊢[PRAAx] le ((D*U)*one) (one*(U*D)) := by ipra_le!
  have cap := bounded_radius_mono _ _ _ _ _ hUD (le_refl one) pay prod
  have rawCanonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical v :=
    GaussianRadiusExponentialName.sample_canonical powerExponentF (powerRadius z B a b) p
      (powerExponentData z B a b)
  have moved := distance_mul_left hU hD h (contraction_radius U)
  have fit : Γ ⊢[PRAAx] le ((D*num 8)*U) (num 8*(U*D)) := by ipra_le!
  have near := distance_radius_mono _ _ _ _ _ _ hUD hU fit moved
  exact .andI cap (distance_congr (qmul_one_right v rawCanonical) (.eqRefl _) (.eqRefl _) (.eqRefl _) near)

theorem phase_bounds (p z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (hz : Γ ⊢[PRAAx] ZT.eq (re z) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (phase p z B a b) one one ⋏
      distanceBounded (rawPhase p z B a b) (phase p z B a b) (num 8) (unit p) :=
  phase_bounds_of_raw_bound p z B a b (raw_phase_bound p z B a b hs hz)

def gridData (p z B V : PTm n) : PTm n := pairT (pairT p z) (pairT B V)

ipra_subst gridData

/-- Phase at the positive endpoint `(i+1)/V` of the original grid. -/
def gridPhase : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  phase (fstT a) (sndT a) (fstT b) (succ (var 0)) (sndT b)

theorem grid_phase_at (p z B V i : PTm n) :
    Γ ⊢[PRAAx] inst2 gridPhase i (gridData p z B V) ≐ phase p z B (succ i) V := by
  simp only [gridPhase, inst2, gridData, subst_phase, subst_fstT, subst_sndT, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp

theorem grid_phase_units (p z B V H : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hz : Γ ⊢[PRAAx] ZT.eq (re z) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] unitAmplitudes gridPhase H (gridData p z B V) := by
  unfold unitAmplitudes
  ipra_enter [_hi] with [hB, hV, hz] using [subst_gridData, subst_re]
  ipra_scope i sh _
  have src := Prf.andI hB (Prf.andI (Common.one_le_succ i) hV)
  exact bound_congr (grid_phase_at (sh p) (sh z) (sh B) (sh V) i).eqSymm (.eqRefl _) (.eqRefl _)
    (phase_bounds (sh p) (sh z) (sh B) (succ i) (sh V) src hz).andE₁

#print axioms exponent_nonpositive
#print axioms phase_bounds
#print axioms grid_phase_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPhase
