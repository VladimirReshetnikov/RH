import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricDifferences
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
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
open GaussianGeometricSlope (slope subst_slope power_error_at_prefix)
open GaussianPolynomialForwardDifferenceNormalization (normalized inversePower subst_inversePower)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply termsEqual)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalPowerAlgebra (commute_nested power_product)
open GaussianRationalReciprocal (subst_power)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SignedGammaGeometricDifferences (term rowBody row_at samples finite_difference)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_distanceBounded)
open GaussianRationalPowerDifference (budget)
open GaussianRationalReciprocal (power power_canonical power_zero qone reciprocal)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianScalarExponentialProductTail (termsBounded term_bound_at subst_termsBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
    ipra_enter [hi] with [apart := hne, step := hstep,
      amplitude := hWeight] using [GaussianRationalLowerBounds.subst_lower, subst_qsub, subst_sndT,
      GaussianRationalReciprocal.subst_qone, one, PTm.subst_succ, PTm.subst_zero, subst_distanceBounded,
      subst_termsBounded, subst_fstT]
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
    have hB' : Δ ⊢[PRAAx] le one B' := (Order.shift_one_le hB).wk
    have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
    have disk : Δ ⊢[PRAAx] bounded u one one := by
      have shape : Δ ⊢[PRAAx] bounded (Syn.shift (sndT p)) (Syn.shift one) one :=
        (GaussianRationalMetric.shift_bounded_one hu).wk
      simpa only [u,p',Syn.shift,subst_sndT,one,PTm.subst_succ,PTm.subst_zero] using shape
    have small : Δ ⊢[PRAAx] le (N'*A') B' := by
      simpa only [N',A',B',Syn.shift,PTm.subst_mul] using (Order.shift_le hsmall).wk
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
