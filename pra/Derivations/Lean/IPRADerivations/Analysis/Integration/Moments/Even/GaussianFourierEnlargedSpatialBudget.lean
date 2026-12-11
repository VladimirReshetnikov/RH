import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierIntegerMesh

/-! A freely enlarged frequency-panel count funds spatial alignment and
later phase observations without changing the endpoint or its chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierEnlargedSpatialBudget

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone mesh_positive)
open GaussianEvenMomentWholeLine (count endpoints_cofinal query)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCandidateErrorBudget (candidateCost candidateClockCost stepSizeCost)
open GaussianFourierCofinalTransform (Grid gridWithRatioPanels)
open GaussianFourierFrequencyErrorBudget (frequencyCost frequencyClockCost)
open GaussianFourierGridRate (panels curvature intercept rounding)
open GaussianFourierIntegerMesh (enlargedGridWithRatio)
open GaussianGammaHalfIntegerDomain (radius)
open GaussianRationalHorner (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def enlargedGrid (M B t J e b c d : PTm n) : Grid n :=
  enlargedGridWithRatio (fun F => M*F) B t J e b c d

theorem base_height (M B t J e b c d : PTm n) :
    (enlargedGrid M B t J e b c d).height = (gridWithRatioPanels id B t one one c d).height := rfl

theorem multiplier_grows (B t J e b c d M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    let base := (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels
    Γ ⊢[PRAAx] le base (M*base) :=
  le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right _ hM)

/-- The enlarged quadrature uses the original exact integer endpoint
and already has a dyadic left-prefix budget. -/
theorem endpoint_geometry (M B t J e b c d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let g := enlargedGrid M B t J e b c d
    Γ ⊢[PRAAx] (one+g.width ≐ g.spatialDenominator*g.height) ⋏
      le one g.width ⋏ le (num 12*unit t) g.spatialDenominator := by
  intro g
  let s := g.residual
  let r := g.cutoff
  let C := g.width
  let E := g.spatialDenominator
  let T := g.height
  have endpoint : Γ ⊢[PRAAx] one+C ≐ E*T :=
    GaussianEulerQuadraticCutoffGeometry.exact_right_endpoint (GaussianEvenMomentIntegral.cutoff r zero c d)
      two (radius zero) d hd
  have hE : Γ ⊢[PRAAx] le one E := GaussianGammaIntegralCutoffs.eta_den_positive _ _ _
  have twoT : Γ ⊢[PRAAx] le two T := by
    have grow : Γ ⊢[PRAAx] le two r :=
      le_trans (le_add_left two (num 6*d*unit (s+num 3))) (le_add_left _ _)
    exact le_trans grow (endpoints_cofinal r zero c d hd).andE₂
  have width : Γ ⊢[PRAAx] le one C := by
    have twice := le_trans (le_congr (one_mul two) (.eqRefl _) (mul_le_mul_right two hE)) (mul_le_mul_left E twoT)
    have addOne : Γ ⊢[PRAAx] le (one+one) (one+C) :=
      le_congr (by ipra_ring) endpoint.eqSymm twice
    ipra_le sl addOne
  have hr : Γ ⊢[PRAAx] le (exponent (num 24) t) r :=
    le_trans (le_add_right _ (exponent (num 18*B) (s+num 3))) (le_add_right _ _)
  have h24 := le_trans (query_budget (Γ := Γ) (num 24) t)
    (le_trans (dyadic_monotone _ _ hr) (endpoints_cofinal r zero c d hd).andE₁)
  change Γ ⊢[PRAAx] le (num 24*unit t) E at h24
  have pref : Γ ⊢[PRAAx] le (num 12*unit t) E := by ipra_le 12*𝔞 (unit t)+sl h24
  exact .andI endpoint (.andI width pref)

/-- The original panel formula dominates the requested enlargement and
also pays the one-cell phase restriction for every retained frequency. -/
theorem spatial_panels (M B t J j e b c d : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hJ : Γ ⊢[PRAAx] le one J) (he : Γ ⊢[PRAAx] le one e)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] le j J) (hd : Γ ⊢[PRAAx] le one d) :
    let g := enlargedGrid M B t J e b c d
    Γ ⊢[PRAAx] le M g.spatialPanels ⋏ le ((e*j)*g.width) (b*(g.spatialDenominator*g.spatialPanels)) := by
  intro g
  let r := g.cutoff
  let C := g.width
  let E := g.spatialDenominator
  let R := g.phaseRadius
  let F := g.frequencyPanels
  let F₀ := (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels
  let V := g.refinement
  let N := g.spatialPanels
  let k := J*e
  let Y := unit (succ (g.residual+num 3))
  have hC := (endpoint_geometry (Γ := Γ) M B t J e b c d hd).andE₂.andE₁
  have hE : Γ ⊢[PRAAx] le one E := GaussianGammaIntegralCutoffs.eta_den_positive _ _ _
  have hbE := positive_product (Γ := Γ) b E hb hE
  have hBase : Γ ⊢[PRAAx] le one F₀ :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
  have extra : Γ ⊢[PRAAx] le M F := by
    have pos := positive_product (Γ := Γ) J F₀ hJ hBase
    exact le_congr (Common.mul_one_right M) (by unfold F; change Γ ⊢[PRAAx] M*(J*F₀) ≐ J*(M*F₀); ipra_ring)
      (mul_le_mul_left M pos)
  have hF := le_trans hM extra
  have body : Γ ⊢[PRAAx] le (k*F*C) V := by
    let X := c*(C*intercept one C)
    let Z := curvature R (k*F) (b*F) one C E c d
    change Γ ⊢[PRAAx] le (k*F*C) (one+(X+k*F*C+Z)*Y)
    have alg : Γ ⊢[PRAAx] le (k*F*C) ((k*F*C)*Y) :=
      le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (k*F*C) (unit_positive _))
    ipra_le 1+(𝔞 X+𝔞 Z)*𝔞 Y+sl alg
  have coarse : Γ ⊢[PRAAx] le one (count r zero c d) := mesh_positive _ _ _
  have ref : Γ ⊢[PRAAx] le V N :=
    le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V coarse)
  have stronger := le_trans body ref
  have hkc := positive_product (Γ := Γ) k C (positive_product _ _ hJ he) hC
  have simple : Γ ⊢[PRAAx] le F (k*F*C) :=
    le_congr (one_mul F) (by ipra_ring) (mul_le_mul_right F hkc)
  have maxK : Γ ⊢[PRAAx] le ((e*j)*C) (k*F*C) := by
    have upper : Γ ⊢[PRAAx] le (e*j) k := le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left e hj)
    have grow : Γ ⊢[PRAAx] le k (k*F) :=
      le_congr (Common.mul_one_right k) (.eqRefl _) (mul_le_mul_left k hF)
    exact mul_le_mul_right C (le_trans upper grow)
  have withDen : Γ ⊢[PRAAx] le N (b*(E*N)) :=
    le_congr (one_mul N) (by ipra_ring) (mul_le_mul_right N hbE)
  exact .andI (le_trans extra (le_trans simple stronger)) (le_trans maxK (le_trans stronger withDen))

/-- The actual Gaussian observation clock dominates the enlarged
panel count in dyadic units. -/
theorem spatial_clock (M B t J e b c d : PTm n) :
    let g := enlargedGrid M B t J e b c d
    Γ ⊢[PRAAx] le g.spatialPanels (unit g.clock) := by
  intro g
  let r := g.cutoff
  let R := g.phaseRadius
  let N := g.spatialPanels
  let F := g.frequencyPanels
  let T := g.height
  let E := g.spatialDenominator
  let P := g.clock
  let A := rounding R*N
  let body := A+num 12*(d*((E*N)*(E*N)))+frequencyClockCost t R F T+candidateClockCost t (num 18*T) F
  let u := succ (g.residual+num 3)
  have later : Γ ⊢[PRAAx] le (exponent body u) P :=
    le_add_left (exponent body u) (query r zero c d)
  have units := le_trans (query_budget (Γ := Γ) body u) (dyadic_monotone _ _ later)
  have bigger : Γ ⊢[PRAAx] le A body :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have hA : Γ ⊢[PRAAx] le one (rounding R) := by
    unfold rounding
    ipra_le 20*𝔞 (GaussianCyclicExponentialSamples.sampleBound R)+36*𝔞 (GaussianCyclicExponentialSamples.sampleBound R)+53
  have grow : Γ ⊢[PRAAx] le N A :=
    le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hA)
  have pad : Γ ⊢[PRAAx] le body (body*unit u) :=
    le_congr (Common.mul_one_right body) (.eqRefl _) (mul_le_mul_left body (unit_positive _))
  exact le_trans grow (le_trans bigger (le_trans pad units))

#print axioms endpoint_geometry
#print axioms spatial_panels
#print axioms spatial_clock

end LeanProofs.IPRA.Analysis.GaussianFourierEnlargedSpatialBudget
