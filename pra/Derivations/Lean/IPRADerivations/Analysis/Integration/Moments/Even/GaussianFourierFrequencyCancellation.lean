import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCofinalTransform
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTangent

/-! Frequency subdivision rescales a rational numerator and denominator
by the same positive factor. It leaves the actual sampled Fourier and
comparison Gaussian programs extensionally equal on this grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierFrequencyCancellation

open_ipra
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianEulerIntegrandName (decayData decayF decayPoint)
open GaussianFourierCofinalTransform (cofinal_fourier_transform grid initialReference)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierGridTelescope (gridBody gridData grid_at subst_gridData)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierMomentGrid (zeroMoment)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierPhasePoint (point native subst_point)
open GaussianFourierProductCell (observation)
open GaussianGammaCanonicalExponent (constantF)
open GaussianGammaFiniteApproximantName (exponentialInputData)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRadiusExponentialName (sample subst_sample)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalHorner (ofGaussian_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (leftSum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open MetricTactics (qnegative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_cancel (negative : Bool) (A B F : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] point negative (A*F) (B*F) ≐ point negative A B :=
  (point_scale negative A B F F hB hF).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (fraction_one F hF)).eqTrans
      (qmul_one_right _ (ofGaussian_canonical (native negative A) B hB)))

/-- The original phase sample depends only on its rational frequency. -/
theorem observation_cancel (negative : Bool) (p R k b A B c d F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] observation negative p R (k*F) (b*F) A B c d ≐ observation negative p R k b A B c d := by
  have eq : Γ ⊢[PRAAx] point negative ((k*F)*A) ((b*F)*B) ≐ point negative ((k*A)*F) ((b*B)*F) := by
    ipra_congr (point negative (var 0) (var 1) : PTm 2) with [by ipra_ring, by ipra_ring]
  have known := eq.eqTrans (point_cancel negative (k*A) (b*B) F (positive_product _ _ hb hB) hF)
  have phaseRead : Γ ⊢[PRAAx] phase negative p R ((k*F)*A) ((b*F)*B) ≐ phase negative p R (k*A) (b*B) := by
    ipra_congr (sample constantF (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl R, .eqRefl p, known] using [phase]
  exact qmul_congr (.eqRefl _) phaseRead

private theorem zero_moment_cancel (negative : Bool) (p R k b a C E N c d F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] zeroMoment negative p R (k*F) (b*F) a C E N c d ≐ zeroMoment negative p R k b a C E N c d := by
  unfold zeroMoment leftSum
  apply qmul_congr (.eqRefl _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hb, hE, hN, hF] using [subst_gridData]
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let A := sh a*sh N+sh C*var 0
  let B := sh E*sh N
  have left := grid_at (Γ := Δ) false negative (var 0) (sh p) (sh R) (sh k*sh F) (sh b*sh F)
    (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
  have right := grid_at (Γ := Δ) false negative (var 0) (sh p) (sh R) (sh k) (sh b) (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
  exact left.eqTrans ((observation_cancel negative (sh p) (sh R) (sh k) (sh b) A B (sh c) (sh d) (sh F)
    hb (positive_product _ _ hE hN) hF).eqTrans right.eqSymm)

/-- The actual finite Fourier mass depends on the rational frequency,
independently of its common numerator-denominator scale. -/
theorem mass_cancel (p R k b a C E N c d F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] mass p R (k*F) (b*F) a C E N c d ≐ mass p R k b a C E N c d :=
  qadd_congr (zero_moment_cancel false p R k b a C E N c d F hb hE hN hF)
    (zero_moment_cancel true p R k b a C E N c d F hb hE hN hF)

/-- Exact cancellation in the original sampled real Gaussian. -/
theorem weight_cancel (p k b c d F : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one d) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] weight p (k*F) (b*F) c d ≐ weight p k b c d := by
  let P := c*(k*k)
  let D := d*(b*b)
  let K := F*F
  have left : Γ ⊢[PRAAx] c*((k*F)*(k*F)) ≐ K*P := by unfold K P; ipra_ring
  have right : Γ ⊢[PRAAx] d*((b*F)*(b*F)) ≐ K*D := by unfold K D; ipra_ring
  have reduced := (fraction_congr _ _ _ _ left right).eqTrans
    (fraction_cancel K P D (positive_product _ _ hF hF) (positive_product _ _ hd (positive_product _ _ hb hb)))
  have ex : Γ ⊢[PRAAx] decayPoint (c*((k*F)*(k*F))) (d*((b*F)*(b*F))) ≐ decayPoint (c*(k*k)) (d*(b*b)) :=
    qnegative_congr reduced
  unfold weight decayData
  apply congrAp2 decayF (.eqRefl p)
  ipra_congr (exponentialInputData constantF (var 0) : PTm 1) with [ex] using [exponentialInputData]

/-- The cofinal Gaussian Fourier formula stated at the original
rational frequency `e/b`, with the internal subdivision removed. -/
theorem cofinal_fourier_transform_unscaled (t e b c d : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := grid t e b c d
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius e b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock e b c d (initialReference g.cutoff c d)) (num 3) (GaussianCoefficientNameBounds.unit t) := by
  intro g
  let F := g.frequencyPanels
  let k := e*F
  let β := b*F
  let p := g.clock
  let R := g.phaseRadius
  let C := g.width
  let E := g.spatialDenominator
  let N := g.spatialPanels
  let T := g.height
  let Z := initialReference g.cutoff c d
  have hF : Γ ⊢[PRAAx] le one F :=
    le_trans (le_add_right one (e*T)) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
  have hE : Γ ⊢[PRAAx] le one E := GaussianGammaIntegralCutoffs.eta_den_positive _ _ _
  have hN : Γ ⊢[PRAAx] le one N := positive_product g.refinement
    (GaussianEvenMomentWholeLine.count g.cutoff zero c d) (le_add_right one _) (GaussianCompactRiemannName.mesh_positive _ _ _)
  have h4 : Γ ⊢[PRAAx] le one (num 4*c) :=
    positive_product _ _ (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_le 3) hc
  have left : Γ ⊢[PRAAx] mass p R k β one C E N c d ≐ mass p R e b one C E N c d :=
    mass_cancel p R e b one C E N c d F hb hE hN hF
  have right : Γ ⊢[PRAAx] gaussian p k β c d Z ≐ gaussian p e b c d Z :=
    qmul_congr (.eqRefl Z) (weight_cancel p e b d (num 4*c) F hb h4 hF)
  exact distance_congr left right (.eqRefl _) (.eqRefl _) (cofinal_fourier_transform t e b c d he hb hc hd)

#print axioms mass_cancel
#print axioms weight_cancel
#print axioms cofinal_fourier_transform_unscaled

end LeanProofs.IPRA.Analysis.GaussianFourierFrequencyCancellation
