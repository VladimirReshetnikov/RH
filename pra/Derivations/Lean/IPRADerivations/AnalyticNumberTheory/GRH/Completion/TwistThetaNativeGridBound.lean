import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativePanelBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRefinedGridQuadrature

/-! Native finite theta integral samples over a whole detector grid,
with the original shrunken detector score and an explicit phase payment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeGridBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalFubini (rowBody)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance)
open GaussianRootSchedule (subst_binaryLength)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalFiniteFubini (row)
open RationalFiniteSum (termwiseLE)
open RationalSumAdditivity (addedBody added_term)
open RationalSumConstants (constantBody term_constant)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaCoefficientPhaseTransfer (rowError subst_rowError)
open TwistThetaDetectorFubini (weightedEntries)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaDetectorSamples (gridData subst_gridData harmonicWeight samplePanels)
open GaussianWeightedNormRoots (bracket)
open TwistThetaNativePanelBound (native_integrand_on_detector_panel)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelIntegralBound (panelMesh panelPrecision)
open TwistThetaPhasePrecision (phaseCost phasePrecision)
open TwistThetaRefinedGridQuadrature (refinedGrid refinedGridBody refined_grid_term refined_grid_from_order coarse_term)
open TwistThetaRefinedPanelQuadrature (refinedPanel fineBody fineValue fine_value_at fine_panel_geometry
  refinementData subst_refinementData subst_panelMesh subst_panelPrecision subst_lowerSample refined_panel_from_order)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst phasePrecision [phaseCost, subst_binaryLength, subst_rowError]

private theorem native_fine_value_bound (f g : PTm 2) (a L T S K panel prime R j p q x y z s H : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (inside : Γ ⊢[PRAAx] lt panel (panelCount K T)) (ha : Γ ⊢[PRAAx] lt a R)
    (mesh : Γ ⊢[PRAAx] le (panelMesh (coefficientCutoff T) T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) p)
    (clockQ : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff T+L) y)
    (phase : Γ ⊢[PRAAx] termsDistance f g (coefficientCutoff T+L) x y rowError (unit s))
    (shorter : Γ ⊢[PRAAx] le T S) (clock : Γ ⊢[PRAAx] le (phasePrecision S) s) :
    let N := coefficientCutoff T
    let U := K+panel
    let V := T*K
    let old := lowerSample g N prime U V j q y z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (fineValue f a (N+L) prime U V R j p x z H)
      (add (multiply old (fraction V U)) (fraction one (num 1024))) := by
  intro N U V old
  let A := U*R+a
  let B := V*R
  let t := thetaSum f (N+L) (succ prime) A B j p x z
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hK,hT] using [V]
  ipra_rcases (fine_panel_geometry a U V R hU hV hR ha) as ⟨hA,hB,left,right⟩
  exact native_integrand_on_detector_panel f g L T S K panel prime A B j p q x y z s _ hT hK hB inside left right
    mesh hj clockP clockQ coef phase shorter clock (bracket t B A H hA hH).andE₂.andE₁

/-- The fine native panel sum pays the literal shrunken detector panel
and `1/(1024*T*K)`, uniformly over all fine subdivisions and cutoffs. -/
theorem native_refined_panel_upper (f g : PTm 2) (L T S K panel prime R j p q x y z s H : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (inside : Γ ⊢[PRAAx] lt panel (panelCount K T))
    (mesh : Γ ⊢[PRAAx] le (panelMesh (coefficientCutoff T) T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) p)
    (clockQ : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff T+L) y)
    (phase : Γ ⊢[PRAAx] termsDistance f g (coefficientCutoff T+L) x y rowError (unit s))
    (shorter : Γ ⊢[PRAAx] le T S) (clock : Γ ⊢[PRAAx] le (phasePrecision S) s) :
    let N := coefficientCutoff T
    let U := K+panel
    let V := T*K
    let detector := lowerSample g N prime U V j q y z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (refinedPanel f (N+L) prime U V R j p x z H)
      (add (multiply (fraction one U) detector) (fraction one (num 1024*V))) := by
  intro N U V detector
  let data := refinementData (N+L) prime U V R j p x z H
  let e : PTm n := fraction one (num 1024)
  let bound := add (multiply detector (fraction V U)) e
  have each : Γ ⊢[PRAAx] termwiseLE (fineBody f) constantBody R data bound := by
    unfold termwiseLE
    ipra_enter [ha] with [hT, hK, hR, hH, inside, mesh, hj, clockP, clockQ, coef, phase, shorter, clock]
      using [subst_refinementData, subst_panelCount, subst_panelMesh, subst_panelPrecision, subst_unitAmplitudes,
        subst_lowerSample, subst_add, subst_multiply, subst_fraction, data, N, U, V, e, bound, detector,
        coefficientCutoff, rootScale, subst_termsDistance, subst_rowError, subst_unit, subst_phasePrecision]
    let sh (w : PTm n) := Syn.shift w
    let a : PTm (n+1) := var 0
    simp only [term_constant]
    have read := fine_value_at (Γ := lt a (sh R) :: Γ.map Fm.shift) f a (coefficientCutoff (sh T)+sh L)
      (sh prime) (sh K+sh panel) (sh T*sh K) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    exact rationalLE_congr read.eqSymm (.eqRefl _)
      (native_fine_value_bound f g a (sh L) (sh T) (sh S) (sh K) (sh panel) (sh prime) (sh R) (sh j)
        (sh p) (sh q) (sh x) (sh y) (sh z) (sh s) (sh H) hT hK hR hH inside ha mesh hj clockP clockQ coef
        phase shorter clock)
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hT,hK] using [V]
  exact refined_panel_from_order f _ prime U V R j p x z H detector (num 1024) hU hV hR (by ipra_pos) each

/-- Every cofinal finite native refinement of one theta series costs the
original shrunken score plus `1/64` in total phase and quadrature error. -/
theorem native_refined_grid_upper (f g : PTm 2) (L K T S prime R j p q x y z s H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (mesh : Γ ⊢[PRAAx] le (panelMesh (coefficientCutoff T) T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) p)
    (clockQ : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff T+L) y)
    (phase : Γ ⊢[PRAAx] termsDistance f g (coefficientCutoff T+L) x y rowError (unit s))
    (shorter : Γ ⊢[PRAAx] le T S) (clock : Γ ⊢[PRAAx] le (phasePrecision S) s) :
    let N := coefficientCutoff T
    let data := gridData N K T j q y z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (refinedGrid f (N+L) prime K T R j p x z H)
      (add (row (weightedEntries (samplePanels g) harmonicWeight) prime (panelCount K T) data) (fraction one (num 64))) := by
  intro N data
  let c := rowBody (weightedEntries (samplePanels g) harmonicWeight)
  let P := panelCount K T
  let D := num 1024*(T*K)
  let ε := fraction one D
  let fine := refinementData (N+L) prime K T R j p x z H
  let coarse := pairT prime data
  have each : Γ ⊢[PRAAx] termwiseLE (refinedGridBody f) (addedBody c constantBody) P fine (pairT coarse ε) := by
    unfold termwiseLE
    ipra_enter [hi] with [hK, hT, hR, hH, mesh, hj, clockP, clockQ, coef, phase, shorter, clock]
      using [subst_panelCount, subst_panelMesh, subst_panelPrecision, subst_unitAmplitudes, subst_refinementData,
        subst_gridData, subst_fraction, data, coarse, fine, D, ε, P, N, coefficientCutoff, rootScale,
        subst_termsDistance, subst_rowError, subst_unit, subst_phasePrecision]
    let sh (w : PTm n) := Syn.shift w
    let a : PTm (n+1) := var 0
    let Δ := lt a (panelCount (sh K) (sh T)) :: Γ.map Fm.shift
    let ε' := fraction one (num 1024*(sh T*sh K))
    let N' := coefficientCutoff (sh T)
    let data' := gridData N' (sh K) (sh T) (sh j) (sh q) (sh y) (sh z) (rootScale (sh T))
    have lhs := refined_grid_term (Γ := Δ) f a (N'+sh L) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    have rhs := (added_term (Γ := Δ) c constantBody a (pairT (sh prime) data') ε').eqTrans
      (add_congr (coarse_term g a N' (sh prime) (sh K) (sh T) (sh j) (sh q) (sh y) (sh z)) (by rw [term_constant]; exact .eqRefl _))
    exact rationalLE_congr lhs.eqSymm rhs.eqSymm
      (native_refined_panel_upper f g (sh L) (sh T) (sh S) (sh K) a (sh prime) (sh R) (sh j) (sh p) (sh q)
        (sh x) (sh y) (sh z) (sh s) (sh H) hT hK hR hH hi mesh hj clockP clockQ coef phase shorter clock)
  exact refined_grid_from_order f g N (N+L) K T prime R j p q x y z H (num 1024) (num 64) hK hT
    (by ipra_pos) (by ipra_pos) (by ipra_le!) each

#print axioms native_refined_grid_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeGridBound
