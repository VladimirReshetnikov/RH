import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricDifferences
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Polynomials.FiniteDifferences.GaussianPolynomialForwardDifferenceNormalization

import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalRowBudgetSum
/-!
# Normalize the geometric factors at the original arithmetic indices

For a nonzero step (u−1), the factor (u^i−1)/(u−1) is the exact finite
geometric sum. Its distance from the integer i controls the error of
replacing the normalized geometric kernel by the power in the moment.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialForwardDifferenceNormalization (normalized inversePower subst_inversePower)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_congr_bounded sum_multiply termsEqual)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalPowerAlgebra (commute_nested power_product)
open GaussianRationalReciprocal (subst_power)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SignedGammaGeometricDifferences (term rowBody row_at sample samples finite_difference)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_one)
open GaussianNameArithmetic (sum_difference sum_difference_cancel_left)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_same norm_from_distance_same)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (budget power_distance_bound unit_disk_power_difference)
open GaussianRationalReciprocal (power power_canonical power_succ power_zero qone qone_bounded reciprocal)
open GaussianRationalRiemannRefinement (constantBody termsDistance)
open GaussianScalarExponentialProductTail (termsBounded term_bound_at subst_termsBounded)
open GaussianRationalRoundedPower (multiplication_difference qone_power)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qsub_congr)
open GaussianReciprocalHorner (qadd_commutative qmul_associative qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def powerBody : PTm 2 := power (var 1) (var 0)

def geometricSum (u i : PTm n) : PTm n := sum powerBody i u

ipra_subst geometricSum

def slope (u i : PTm n) : PTm n := qmul (reciprocal (qsub u qone)) (qsub (power u i) qone)

ipra_subst slope

private theorem geometric_sum_succ (u i : PTm n) :
    Γ ⊢[PRAAx] geometricSum u (succ i) ≐ qadd (geometricSum u i) (power u i) := by
  simpa only [geometricSum,powerBody,inst2,GaussianRationalReciprocal.subst_power,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
    (GaussianRationalFiniteSum.sum_succ (Γ := Γ) powerBody i u)

private theorem telescope (a b c : PTm n) :
    Γ ⊢[PRAAx] qsub a c ≐ qadd (qsub b c) (qsub a b) :=
  ((qsub_congr (.eqRefl (qadd b a)) (qadd_commutative c b)).eqTrans
    (sum_difference_cancel_left b a c)).eqSymm.eqTrans (sum_difference b c a b)

private theorem power_increment (u i : PTm n) :
    Γ ⊢[PRAAx] qsub (power u (succ i)) (power u i) ≐ qmul (power u i) (qsub u qone) :=
  (qsub_congr (power_succ u i) (qmul_one_right (power u i) (power_canonical u i)).eqSymm).eqTrans
    (multiplication_difference (power u i) u qone)

private def factorLaw (u i : PTm n) : Fm PTm n :=
  qmul (qsub u qone) (geometricSum u i) ≐ qsub (power u i) qone

ipra_subst factorLaw

private theorem factor_base (u : PTm n) : Γ ⊢[PRAAx] factorLaw u zero := by
  unfold factorLaw geometricSum
  exact ((qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero powerBody u)).eqTrans
    (qmul_zero_right _)).eqTrans
    ((qsub_congr (power_zero u) (.eqRefl qone)).eqTrans (GaussianCoefficientNormOrder.qsub_self qone)).eqSymm

private theorem factor_succ (u i : PTm n) (ih : Γ ⊢[PRAAx] factorLaw u i) :
    Γ ⊢[PRAAx] factorLaw u (succ i) := by
  unfold factorLaw at ih ⊢
  let d := qsub u qone
  let X := power u i
  have step : Γ ⊢[PRAAx] qmul d X ≐ qsub (power u (succ i)) X :=
    (qmul_commutative d X).eqTrans (power_increment u i).eqSymm
  exact (qmul_congr (.eqRefl d) (geometric_sum_succ u i)).eqTrans
    ((qmul_add d (geometricSum u i) X).eqTrans
      ((qadd_congr ih step).eqTrans (telescope (power u (succ i)) X qone).eqSymm))

theorem geometric_factor (u i : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub u qone) (geometricSum u i) ≐ qsub (power u i) qone := by
  have all : Γ ⊢[PRAAx] .all (factorLaw (Syn.shift u) (var 0)) := by
    ipra_qfind [subst_factorLaw]
    · exact factor_base u
    · exact factor_succ (Syn.shift u) (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] factorLaw u i
  simpa only [subst_factorLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE i

theorem slope_eq_sum (u i D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] lower (qsub u qone) one D) :
    Γ ⊢[PRAAx] slope u i ≐ geometricSum u i := by
  let d := qsub u qone
  let v := reciprocal d
  let S := geometricSum u i
  have inverse : Γ ⊢[PRAAx] qmul v d ≐ qone :=
    (qmul_commutative v d).eqTrans (reciprocal_identity_of_lower d one D (le_refl one) hD h)
  exact (qmul_congr (.eqRefl v) (geometric_factor u i).eqSymm).eqTrans
    ((qmul_associative v d S).eqSymm.eqTrans
      ((qmul_congr inverse (.eqRefl S)).eqTrans
        (one_mul_canonical S (GaussianRationalFiniteSum.sum_canonical powerBody i u))))

private theorem constant_sum_index (i : PTm n) :
    Γ ⊢[PRAAx] sum constantBody i qone ≐ radiusPoint i one := by
  have unit := (radius_one (Γ := Γ) (n := n)).eqSymm
  exact (GaussianRationalRiemannRefinement.constant_sum qone i).eqTrans
    ((GaussianRationalNaturalScale.natScale_congr (.eqRefl i) unit).eqTrans
      ((GaussianEulerIncompleteFactorialDenominator.scaled_radius i one one (le_refl one)).eqTrans
        (radius_congr (Common.mul_one_right i) (.eqRefl one))))

/-- Each unit-disk factor in the geometric sum differs from one by at most
its exponent times the input step bound. The sum pays a quadratic budget. -/
theorem geometric_sum_near_index (u i A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hstep : Γ ⊢[PRAAx] distanceBounded u qone A B) :
    Γ ⊢[PRAAx] distanceBounded (geometricSum u i) (radiusPoint i one) (i*(i*A)) B := by
  have rows : Γ ⊢[PRAAx] termsDistance powerBody constantBody i u qone (i*A) B := by
    refine .allI (.impI ?_)
    let I := Syn.shift i
    let U := Syn.shift u
    let A' := Syn.shift A
    let B' := Syn.shift B
    let j : PTm (n+1) := var 0
    let Δ := lt j I :: Γ.map Fm.shift
    have hB' : Δ ⊢[PRAAx] le one B' := (Order.shift_one_le hB).wk
    have hU : Δ ⊢[PRAAx] bounded U one one := by
      have shape : Δ ⊢[PRAAx] bounded U (Syn.shift one) one := (GaussianRationalMetric.shift_bounded_one hu).wk
      simpa only [Syn.shift,one,PTm.subst_succ,PTm.subst_zero] using shape
    have hnear : Δ ⊢[PRAAx] distanceBounded U qone A' B' := by
      simpa only [Δ,U,A',B',Fm.shift,Syn.shift,subst_distanceBounded,GaussianRationalReciprocal.subst_qone]
        using hstep.shift.wk
    have near := unit_disk_power_difference U qone A' B' j hB' hU qone_bounded hnear
    have rad : Δ ⊢[PRAAx] le (j*A') (I*A') :=
      mul_le_mul_right A' (le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt j I))
    have onePower : Δ ⊢[PRAAx] power qone j ≐ qone := by
      simpa only [GaussianRationalSyntheticDivision.qone,GaussianRationalReciprocal.qone] using
        qone_power (Γ := Δ) j
    have here := distance_radius_mono_same hB' rad
      (distance_congr (.eqRefl _) onePower (.eqRefl _) (.eqRefl _) near)
    simpa only [termsDistance,Δ,U,A',B',I,j,Syn.shift,PTm.subst_mul,GaussianRationalReciprocal.subst_qone,
      powerBody,constantBody,inst2,GaussianRationalReciprocal.subst_power,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using here
  exact distance_congr (.eqRefl _) (constant_sum_index i) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance powerBody constantBody i u qone (i*A) B hB rows)

private theorem power_error_at_prefix (u i N k A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hne : Γ ⊢[PRAAx] lower (qsub u qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded u qone A B)
    (hi : Γ ⊢[PRAAx] le i N) (hsmall : Γ ⊢[PRAAx] le (N*A) B) :
    Γ ⊢[PRAAx] distanceBounded (power (slope u i) k) (power (radiusPoint i one) k)
      (budget (N+N) (N*(N*A)) k) B := by
  let I := radiusPoint i one
  let L := slope u i
  have size : Γ ⊢[PRAAx] le (i*A) (N*A) := mul_le_mul_right A hi
  have orig : Γ ⊢[PRAAx] distanceBounded L I (i*(i*A)) B :=
    distance_congr (slope_eq_sum u i D hD hne).eqSymm (.eqRefl I) (.eqRefl _) (.eqRefl _)
      (geometric_sum_near_index u i A B hB hu hstep)
  have nearAtOne : Γ ⊢[PRAAx] distanceBounded L I i one :=
    distance_radius_mono _ _ _ _ _ _ hB (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
        (mul_le_mul_left i (le_trans size hsmall))) orig
  have enlarged := distance_radius_mono_same hB
    (AnalyticNumberTheory.PhiLower.le_mul_mono hi size) orig
  have hI := radius_bounded i one (le_refl (Γ := Γ) one)
  have hL : Γ ⊢[PRAAx] bounded L (N+N) one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one)
      (add_le_add₂ hi hi) (norm_from_distance_same (le_refl one) nearAtOne hI)
  have hi' : Γ ⊢[PRAAx] le i (N+N) := le_trans hi (le_add_right N N)
  exact power_distance_bound L I (N+N) (N*(N*A)) B k hB hL
    (GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one) hi' hI) enlarged

theorem normalized_power_near_index (u i k A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hne : Γ ⊢[PRAAx] lower (qsub u qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded u qone A B) (hsmall : Γ ⊢[PRAAx] le (i*A) B) :
    Γ ⊢[PRAAx] distanceBounded (power (slope u i) k) (power (radiusPoint i one) k)
      (budget (i+i) (i*(i*A)) k) B :=
  power_error_at_prefix u i i k A B D hB hD hu hne hstep (le_refl i) hsmall

/-- One row of the normalized difference. The parameter keeps the original
coefficient input and geometric rate, together with the order. -/
def kernelBody (f : PTm 2) : PTm 2 :=
  let pk := var 1
  let p := fstT pk
  qmul (inst2 f (var 0) (fstT p)) (power (slope (sndT p) (var 0)) (sndT pk))

def momentBody (f : PTm 2) : PTm 2 :=
  let pk := var 1
  let p := fstT pk
  qmul (inst2 f (var 0) (fstT p)) (power (radiusPoint (var 0) one) (sndT pk))

theorem kernel_at (f : PTm 2) (p i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (kernelBody f) i (pairT p k) ≐
      qmul (inst2 f i (fstT p)) (power (slope (sndT p) i) k) := by
  let x := pairT p k
  have fst : Γ ⊢[PRAAx] fstT x ≐ p := fst_pair p k
  have snd : Γ ⊢[PRAAx] sndT x ≐ k := snd_pair p k
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (kernelBody f) ≐ _
  simp only [kernelBody,GaussianRationalHorner.subst_qmul,subst_power,subst_slope,subst_inst2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (qmul (inst2 f (var 0) (fstT (var 1))) (power (slope (sndT (var 1)) (var 0)) (var 2)) : PTm 3)
    with [.eqRefl i,fst,snd]

private theorem moment_at (f : PTm 2) (p i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (momentBody f) i (pairT p k) ≐
      qmul (inst2 f i (fstT p)) (power (radiusPoint i one) k) := by
  let x := pairT p k
  have fst : Γ ⊢[PRAAx] fstT x ≐ p := fst_pair p k
  have snd : Γ ⊢[PRAAx] sndT x ≐ k := snd_pair p k
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (momentBody f) ≐ _
  simp only [momentBody,GaussianRationalHorner.subst_qmul,subst_power,GaussianDominantPairAlgebra.subst_radiusPoint,
    subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    one,PTm.subst_succ,PTm.subst_zero]
  ipra_congr (qmul (inst2 f (var 0) (fstT (var 1))) (power (radiusPoint (var 0) one) (var 2)) : PTm 3)
    with [.eqRefl i,fst,snd]

private theorem scaled_term (f : PTm 2) (p i k : PTm n) :
    Γ ⊢[PRAAx] qmul (inversePower (qsub (sndT p) qone) k) (term f i p zero k) ≐
      inst2 (kernelBody f) i (pairT p k) := by
  let x := inst2 f i (fstT p)
  let u := sndT p
  let D := qsub (power u i) qone
  let W := power D k
  let v := reciprocal (qsub u qone)
  have expand : Γ ⊢[PRAAx] term f i p zero k ≐ qmul x W :=
    (qmul_congr (qmul_congr (.eqRefl x) (power_zero (power u i))) (.eqRefl W)).eqTrans
      ((qmul_associative x qone W).eqTrans
        (qmul_congr (.eqRefl x) (one_mul_canonical W (power_canonical D k))))
  exact (qmul_congr (.eqRefl (power v k)) expand).eqTrans
    ((commute_nested (power v k) x W).eqTrans
      ((qmul_congr (.eqRefl x) (power_product v D k).eqSymm).eqTrans
        (kernel_at f p i k).eqSymm))

theorem normalized_as_sum (f : PTm 2) (p N K : PTm n) :
    Γ ⊢[PRAAx] normalized (samples f p N (succ K) zero) K (qsub (sndT p) qone) ≐
      sum (kernelBody f) N (pairT p K) := by
  let P := inversePower (qsub (sndT p) qone) K
  let x := pairT p (pairT zero K)
  have rows : Γ ⊢[PRAAx] termsEqual (multiplyBody (rowBody f)) (kernelBody f) N (pairT P x) (pairT p K) := by
    refine .allI (.impI ?_)
    let p' := Syn.shift p
    let K' := Syn.shift K
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    let P' := inversePower (qsub (sndT p') qone) K'
    let x' := pairT p' (pairT zero K')
    have step : Δ ⊢[PRAAx] inst2 (multiplyBody (rowBody f)) i (pairT P' x') ≐
        inst2 (kernelBody f) i (pairT p' K') :=
      (multiply_body_at (rowBody f) P' i x').eqTrans
        ((qmul_congr (.eqRefl P') (row_at f p' i zero K')).eqTrans (scaled_term f p' i K'))
    simpa only [termsEqual,Δ,p',K',i,P',x',P,x,Syn.shift,subst_pairT,subst_inversePower,
      subst_qsub,subst_sndT,GaussianRationalReciprocal.subst_qone,PTm.subst_zero] using step
  exact (qmul_congr (.eqRefl P) (finite_difference f p N K)).eqTrans
    ((sum_multiply (rowBody f) P N x).eqSymm.eqTrans
      (GaussianRationalFiniteSum.sum_congr_bounded (multiplyBody (rowBody f)) (kernelBody f) N (pairT P x) (pairT p K) rows))

/-- The actual normalized difference approximates the power moment over
the same coefficient prefix, with one uniform finite error budget. -/
theorem normalized_against_moment (f : PTm 2) (p N K W A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hne : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A B)
    (hsmall : Γ ⊢[PRAAx] le (N*A) B)
    (hWeight : Γ ⊢[PRAAx] termsBounded f N (fstT p) W one) :
    Γ ⊢[PRAAx] distanceBounded
      (normalized (samples f p N (succ K) zero) K (qsub (sndT p) qone))
      (sum (momentBody f) N (pairT p K))
      (N*(W*budget (N+N) (N*(N*A)) K)) B := by
  let F := kernelBody f
  let G := momentBody f
  let x := pairT p K
  let E := budget (N+N) (N*(N*A)) K
  have rows : Γ ⊢[PRAAx] termsDistance F G N x x (W*E) B := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let p' := Syn.shift p
    let N' := Syn.shift N
    let K' := Syn.shift K
    let W' := Syn.shift W
    let A' := Syn.shift A
    let B' := Syn.shift B
    let D' := Syn.shift D
    let u := sndT p'
    let Δ := lt i N' :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
    have hB' : Δ ⊢[PRAAx] le one B' := (Order.shift_one_le hB).wk
    have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
    have disk : Δ ⊢[PRAAx] bounded u one one := by
      have shape : Δ ⊢[PRAAx] bounded (Syn.shift (sndT p)) (Syn.shift one) one :=
        (GaussianRationalMetric.shift_bounded_one hu).wk
      simpa only [u,p',Syn.shift,subst_sndT,one,PTm.subst_succ,PTm.subst_zero] using shape
    have apart : Δ ⊢[PRAAx] lower (qsub u qone) one D' := by
      simpa only [Δ,u,p',D',Fm.shift,Syn.shift,GaussianRationalLowerBounds.subst_lower,subst_qsub,
        subst_sndT,GaussianRationalReciprocal.subst_qone,one,PTm.subst_succ,PTm.subst_zero] using hne.shift.wk
    have step : Δ ⊢[PRAAx] distanceBounded u qone A' B' := by
      simpa only [Δ,u,p',A',B',Fm.shift,Syn.shift,subst_distanceBounded,subst_sndT,
        GaussianRationalReciprocal.subst_qone] using hstep.shift.wk
    have small : Δ ⊢[PRAAx] le (N'*A') B' := by
      simpa only [N',A',B',Syn.shift,PTm.subst_mul] using (Order.shift_le hsmall).wk
    have amplitude : Δ ⊢[PRAAx] termsBounded f N' (fstT p') W' one := by
      simpa only [Δ,p',N',W',Fm.shift,Syn.shift,subst_termsBounded,
        subst_fstT,one,PTm.subst_succ,PTm.subst_zero] using hWeight.shift.wk
    have kernel := power_error_at_prefix u i N' K' A' B' D' hB' hD' disk apart step (le_of_lt hi) small
    have product := distance_mul_left_one hB' (term_bound_at f N' (fstT p') W' one i amplitude hi) kernel
    have result := distance_congr (kernel_at f p' i K').eqSymm (moment_at f p' i K').eqSymm
      (.eqRefl _) (.eqRefl _) product
    simpa only [termsDistance,Δ,F,G,x,E,p',i,N',K',W',A',B',Syn.shift,subst_pairT,
      PTm.subst_add,PTm.subst_mul,GaussianRationalPowerDifference.subst_budget] using result
  exact distance_congr (normalized_as_sum f p N K).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance F G N x x (W*E) B hB rows)

/-- Exact integer readbacks of the original amplitude rows. -/
def naturalAmplitudeRows (f w : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ radiusPoint (inst2 w (var 0) (Syn.shift x)) one)

ipra_subst naturalAmplitudeRows [Syn.subst_shift, Syn.shift_subst]

private theorem natural_amplitude_at (f w : PTm 2) (N x i : PTm n)
    (rows : Γ ⊢[PRAAx] naturalAmplitudeRows f w N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 f i x ≐ radiusPoint (inst2 w i x) one := by
  ipra_elim rows at i with [hi] using [naturalAmplitudeRows]

/-- With exact nonnegative integer amplitudes, sum the actual weights
instead of using the same uniform row cap at every index. -/
theorem normalized_against_moment_total_weight (f w : PTm 2) (p N K A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hne : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A B)
    (hsmall : Γ ⊢[PRAAx] le (N*A) B)
    (hWeight : Γ ⊢[PRAAx] naturalAmplitudeRows f w N (fstT p)) :
    Γ ⊢[PRAAx] distanceBounded
      (normalized (samples f p N (succ K) zero) K (qsub (sndT p) qone))
      (sum (momentBody f) N (pairT p K))
      (ap2 (sumF w) N (fstT p)*budget (N+N) (N*(N*A)) K) B := by
  let E := budget (N+N) (N*(N*A)) K
  have rows : Γ ⊢[PRAAx] GaussianRationalRowBudgetSum.rowBounds (kernelBody f) (momentBody f) w N
      (pairT p K) (pairT p K) (fstT p) E B := by
    ipra_enter [hi] with [hB,hD,hu,hne,hstep,hsmall,hWeight] using [GaussianRationalRowBudgetSum.rowBounds, E]
    let i : PTm (n+1) := var 0
    let p' := Syn.shift p
    let K' := Syn.shift K
    let B' := Syn.shift B
    let u := sndT p'
    have amp := natural_amplitude_at f w (Syn.shift N) (fstT p') i hWeight hi
    have ker := power_error_at_prefix u i (Syn.shift N) K' (Syn.shift A) B' (Syn.shift D)
      hB hD hu hne hstep (le_of_lt hi) hsmall
    have mult := distance_mul_left_one hB (radius_bounded (inst2 w i (fstT p')) one (le_refl one)) ker
    have left := (kernel_at f p' i K').eqTrans (qmul_congr amp (.eqRefl _))
    have right := (moment_at f p' i K').eqTrans (qmul_congr amp (.eqRefl _))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) mult
  exact distance_congr (normalized_as_sum f p N K).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRowBudgetSum.total_error _ _ _ N _ _ _ E B hB rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricNormalization
