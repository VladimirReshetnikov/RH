import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalIncrement
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierUniformSpatialResidual
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierInitialMass

/-! Cofinal literal Gaussian Fourier quadratures with rational quadratic
coefficient and frequency. The two halves share the original Gaussian
whole-line truncation panels and one refinement and observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierCofinalTransform

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone mesh_positive)
open GaussianEvenMomentWholeLine (count endpoints_cofinal lowerDenominator query span upperEndpoint)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCandidateErrorBudget (candidateCost candidateClockCost stepSizeCost)
open GaussianFourierFrequencyErrorBudget (frequencyCost frequencyClockCost residualCost)
open GaussianFourierFrequencyRecurrence (mass moment)
open GaussianFourierPhasePoint (point)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierFundedMesh (funded_fourier_prefix_zero_anchor)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierGridRate (panels rounding)
open GaussianFourierInitialMass (original_whole_grid_initial_mass)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierUniformSpatialResidual (funded_spatial_residuals_ratio funded_spatial_residual_at_ratio)
open GaussianGammaHalfIntegerDomain (radius)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The parameters of the one cofinal spatial grid and its internal
frequency mesh. `cutoff` is the original whole-line observation index. -/
structure Grid (n : ℕ) where
  residual : PTm n
  cutoff : PTm n
  height : PTm n
  width : PTm n
  spatialDenominator : PTm n
  phaseRadius : PTm n
  frequencyPanels : PTm n
  refinement : PTm n
  spatialPanels : PTm n
  clock : PTm n

def gridWithRatioPanels (adjust : PTm n → PTm n) (B t e b₀ c d : PTm n) : Grid n :=
  let s := exponent (num 3*B*d) t
  let r := exponent (num 24) t+exponent (num 18*B) (s+num 3)+(num 6*d*unit (s+num 3)+two)
  let T := upperEndpoint r zero c d
  let E := lowerDenominator r zero c d
  let C := span r zero c d
  let R := succ (B*T)
  let L := num 18*T
  let F := adjust (one+e*T+frequencyCost t R e T+stepSizeCost e d+candidateCost t L e b₀ c d)
  let refined := panels (s+num 3) R (e*F) (b₀*F) one C E c d
  let N := refined*count r zero c d
  let total := rounding R*N+num 12*(d*((E*N)*(E*N)))+frequencyClockCost t R F T+candidateClockCost t L F
  let p := query r zero c d+exponent total (succ (s+num 3))
  ⟨s,r,T,C,E,R,F,refined,N,p⟩

def gridWithPanels (adjust : PTm n → PTm n) (t e b₀ c d : PTm n) : Grid n := gridWithRatioPanels adjust e t e b₀ c d

def grid (t e b₀ c d : PTm n) : Grid n := gridWithPanels id t e b₀ c d

def initialReference (r c d : PTm n) : PTm n :=
  let A := ap2 GaussianEvenMomentIntegral.nameF r (GaussianEvenMomentIntegral.data zero c d)
  qadd A A

set_option maxHeartbeats 1000000 in
/-- The observation cutoff and phase radius depend only on a bound
for the rational frequency. The numerator and denominator can be
chosen afterwards, and all prefixes still share one spatial grid. -/
theorem cofinal_fourier_transform_with_residual (adjust : PTm n → PTm n) (ratioCap t e b₀ c d i : PTm n)
    (hGrow : Γ ⊢[PRAAx] le (gridWithRatioPanels id ratioCap t e b₀ c d).frequencyPanels
      (gridWithRatioPanels adjust ratioCap t e b₀ c d).frequencyPanels)
    (hi : Γ ⊢[PRAAx] le i (gridWithRatioPanels adjust ratioCap t e b₀ c d).frequencyPanels)
    (cap : Γ ⊢[PRAAx] le e (ratioCap*b₀)) (he : Γ ⊢[PRAAx] le one e) (hb₀ : Γ ⊢[PRAAx] le one b₀)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := gridWithRatioPanels adjust ratioCap t e b₀ c d
    let k := e*i
    let b := b₀*g.frequencyPanels
    let z := mass g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d
    let x := moment g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d
    Γ ⊢[PRAAx]
      distanceBounded z (gaussian g.clock k b c d (initialReference g.cutoff c d)) (num 3) (unit t) ⋏
      bounded (qadd (qmul (point false k b) z) (qmul (decayPoint (two*c) d) x)) one (unit g.residual) := by
  intro g k b z₀ x₀
  let s := g.residual
  let r := g.cutoff
  let T := g.height
  let E := g.spatialDenominator
  let C := g.width
  let R := g.phaseRadius
  let F := g.frequencyPanels
  let F₀ := (gridWithRatioPanels id ratioCap t e b₀ c d).frequencyPanels
  let N := g.spatialPanels
  let p := g.clock
  let L := num 18*T
  let u := s+num 3
  let D := d*((E*N)*(E*N))
  let U := unit t
  let X := unit (succ u)
  let q := query r zero c d
  let A := rounding R*N
  let B := num 12*D
  let J := frequencyClockCost t R F T
  let K := candidateClockCost t L F
  let total := A+B+J+K
  let refinement := g.refinement
  let reference := initialReference r c d
  let fm (k : PTm n) := mass p R k b one C E N c d
  let z := fm zero
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hF₀ : Γ ⊢[PRAAx] le one F₀ := by
    apply le_of_eq_add (d := e*T+frequencyCost t R e T+stepSizeCost e d+candidateCost t L e b₀ c d)
    change Γ ⊢[PRAAx] one+e*T+frequencyCost t R e T+stepSizeCost e d+candidateCost t L e b₀ c d ≐
      one+(e*T+frequencyCost t R e T+stepSizeCost e d+candidateCost t L e b₀ c d)
    ipra_ring
  have hF : Γ ⊢[PRAAx] le one F := le_trans hF₀ hGrow
  have hb := positive_product (Γ := Γ) b₀ F hb₀ hF
  have hU := unit_positive (Γ := Γ) t
  have hX := unit_positive (Γ := Γ) (succ u)
  have hE : Γ ⊢[PRAAx] le one E := GaussianGammaIntegralCutoffs.eta_den_positive _ _ _
  have outputs := endpoints_cofinal r zero c d hd
  have rightSlack : Γ ⊢[PRAAx] le (num 6*d*unit u) r := by
    change Γ ⊢[PRAAx] le (num 6*d*unit u) (exponent (num 24) t+exponent (num 18*ratioCap) u+(num 6*d*unit u+two))
    ipra_le 𝔞 (exponent (num 24) t)+𝔞 (exponent (num 18*ratioCap) u)+2
  have right := le_trans rightSlack outputs.andE₂
  have twoT : Γ ⊢[PRAAx] le two T := by
    have grow : Γ ⊢[PRAAx] le two r := le_trans (le_add_left two (num 6*d*unit u)) (le_add_left _ _)
    exact le_trans grow outputs.andE₂
  have leftSlack : Γ ⊢[PRAAx] le (exponent (num 18*ratioCap) u) r :=
    le_trans (le_add_left _ (exponent (num 24) t)) (le_add_right _ _)
  have chart : Γ ⊢[PRAAx] le (num 18*ratioCap*unit u) E :=
    le_trans (query_budget (num 18*ratioCap) u) (le_trans (dyadic_monotone _ _ leftSlack) outputs.andE₁)
  have left : Γ ⊢[PRAAx] le (num 18*e*unit u) (b₀*E) := by
    ipra_le (18*𝔞(unit u))*sl cap+𝔞 b₀*sl chart
  have exactEndpoint : Γ ⊢[PRAAx] one+C ≐ E*T :=
    GaussianEulerQuadraticCutoffGeometry.exact_right_endpoint (GaussianEvenMomentIntegral.cutoff r zero c d)
      two (radius zero) d hd
  have width : Γ ⊢[PRAAx] le (one+C) (E*T) := le_congr exactEndpoint.eqSymm (.eqRefl _) (le_refl _)
  have hC : Γ ⊢[PRAAx] le one C := by
    have twoWidth := le_trans (le_congr (one_mul two) (.eqRefl _) (mul_le_mul_right two hE)) (mul_le_mul_left E twoT)
    have paid : Γ ⊢[PRAAx] le (one+one) (one+C) := le_congr (by ipra_ring) exactEndpoint.eqSymm twoWidth
    ipra_le sl paid
  have phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀) := by
    change Γ ⊢[PRAAx] le (e*T) (succ (ratioCap*T)*b₀)
    ipra_le 𝔞 T*sl cap+𝔞 b₀
  have phaseStep₀ : Γ ⊢[PRAAx] le (e*T) F₀ := by
    apply le_of_eq_add (d := one+frequencyCost t R e T+stepSizeCost e d+candidateCost t L e b₀ c d)
    change Γ ⊢[PRAAx] one+e*T+frequencyCost t R e T+stepSizeCost e d+candidateCost t L e b₀ c d ≐
      e*T+(one+frequencyCost t R e T+stepSizeCost e d+candidateCost t L e b₀ c d)
    ipra_ring
  have phaseStep : Γ ⊢[PRAAx] le (e*T) F := le_trans phaseStep₀ hGrow
  have frequencyPanels : Γ ⊢[PRAAx] le (frequencyCost t R e T) F :=
    le_trans (le_trans (le_add_left _ (one+e*T)) (le_trans (le_add_right _ _) (le_add_right _ _)) :
      Γ ⊢[PRAAx] le (frequencyCost t R e T) F₀) hGrow
  have comparePanels : Γ ⊢[PRAAx] le (candidateCost t L e b₀ c d) F :=
    le_trans (le_add_left _ _ : Γ ⊢[PRAAx] le (candidateCost t L e b₀ c d) F₀) hGrow
  have stepPanels : Γ ⊢[PRAAx] le (stepSizeCost e d) F :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _) : Γ ⊢[PRAAx] le (stepSizeCost e d) F₀) hGrow
  have ref : Γ ⊢[PRAAx] le one refinement := le_add_right one _
  have coarse : Γ ⊢[PRAAx] le one (count r zero c d) := mesh_positive _ _ _
  have hN := positive_product (Γ := Γ) refinement (count r zero c d) ref coarse
  have meshPay : Γ ⊢[PRAAx] le (panels u R (e*F) (b₀*F) one C E c d) N :=
    le_congr (Common.mul_one_right refinement) (.eqRefl _) (mul_le_mul_left refinement coarse)
  have queryLater : Γ ⊢[PRAAx] le q p := le_add_right _ _
  have clockPay : Γ ⊢[PRAAx] le (total*X) (unit p) :=
    le_trans (query_budget total (succ u)) (dyadic_monotone _ _ (le_add_left (exponent total (succ u)) q))
  have payA : Γ ⊢[PRAAx] le A total := le_trans (le_add_right A B) (le_trans (le_add_right _ J) (le_add_right _ K))
  have payB : Γ ⊢[PRAAx] le B total := le_trans (le_add_left B A) (le_trans (le_add_right _ J) (le_add_right _ K))
  have payJ : Γ ⊢[PRAAx] le J total := le_trans (le_add_left J (A+B)) (le_add_right _ K)
  have payK : Γ ⊢[PRAAx] le K total := le_add_left K _
  have hour := le_trans (mul_le_mul_right X payA) clockPay
  have outerClock : Γ ⊢[PRAAx] le (B*unit u) (unit p) :=
    le_trans (mul_le_mul_left B (dyadic_monotone u (succ u) (le_succ_self u)))
      (le_trans (mul_le_mul_right X payB) clockPay)
  have frequencyClock : Γ ⊢[PRAAx] le J (unit p) :=
    le_trans (le_congr (Common.mul_one_right J) (.eqRefl _) (mul_le_mul_left J hX))
      (le_trans (mul_le_mul_right X payJ) clockPay)
  have comparisonClock : Γ ⊢[PRAAx] le K (unit p) :=
    le_trans (le_congr (Common.mul_one_right K) (.eqRefl _) (mul_le_mul_left K hX))
      (le_trans (mul_le_mul_right X payK) clockPay)
  have ratioCost : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*(num 3*ratioCap*d*U)) := by
    unfold residualCost U
    ipra_le (3*𝔞 d*𝔞(unit t))*sl cap
  have residual : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*((two*c)*unit s)) :=
    le_trans ratioCost (mul_le_mul_left b₀ (le_trans (query_budget (num 3*ratioCap*d) t)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit s) (positive_product _ _ Common.one_le_two hc)))))
  have rows := funded_spatial_residuals_ratio s p R F e b₀ C E N c d T hR hb₀ hF hC hE hN hc hd
    exactEndpoint phaseCap left right meshPay hour outerClock
  have first := funded_fourier_prefix_zero_anchor t s p R F i e b₀ one C E N c d T hi hR hb₀ hF he (le_refl one)
    hE hN hc hd width phaseCap phaseStep frequencyPanels frequencyClock residual stepPanels comparePanels comparisonClock rows
  have zClose : Γ ⊢[PRAAx] distanceBounded z reference (num 8) (unit r) :=
    original_whole_grid_initial_mass r p R b refinement c d hb ref hc hd queryLater
  have hrUnit := unit_positive (Γ := Γ) r
  let W := weight p k b d (num 4*c)
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le 3
  have norm : Γ ⊢[PRAAx] GaussianRationalMetric.bounded W three one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_one (le_add_right two one)
      (GaussianEulerDecayGlobalIncrement.observation_bound p (d*(k*k)) ((num 4*c)*(b*b))
        (positive_product _ _ (positive_product _ _ four hc) (positive_product _ _ hb hb)))
  have second := distance_congr (qmul_commutative W z) (qmul_commutative W reference)
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one hrUnit norm zClose)
  have normalizer : Γ ⊢[PRAAx] le (exponent (num 24) t) r :=
    le_trans (le_add_right _ (exponent (num 18*ratioCap) u)) (le_add_right _ _)
  have fundInitial : Γ ⊢[PRAAx] le (num 24*U) (unit r) :=
    le_trans (query_budget (num 24) t) (dyadic_monotone _ _ normalizer)
  have bridge : Γ ⊢[PRAAx] distanceBounded (gaussian p k b c d z) (gaussian p k b c d reference) one U :=
    distance_radius_mono _ _ _ _ _ _ hrUnit hU (le_congr (by unfold three; ipra_ring) (one_mul _).eqSymm fundInitial) second
  have even := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two+one ≐ num 3) (.eqRefl _)
    (distance_triangle_same _ _ _ two one U hU first bridge)
  have atNode := funded_spatial_residual_at_ratio s p R F i e b₀ C E N c d T hR hb₀ hF hC hE hN hc hd hi
    exactEndpoint phaseCap left right meshPay hour outerClock
  exact .andI even atNode

/-- The original even transform at every prefix of the cofinal grid. -/
theorem cofinal_fourier_transform_ratio (adjust : PTm n → PTm n) (ratioCap t e b₀ c d i : PTm n)
    (hGrow : Γ ⊢[PRAAx] le (gridWithRatioPanels id ratioCap t e b₀ c d).frequencyPanels
      (gridWithRatioPanels adjust ratioCap t e b₀ c d).frequencyPanels)
    (hi : Γ ⊢[PRAAx] le i (gridWithRatioPanels adjust ratioCap t e b₀ c d).frequencyPanels)
    (cap : Γ ⊢[PRAAx] le e (ratioCap*b₀)) (he : Γ ⊢[PRAAx] le one e) (hb₀ : Γ ⊢[PRAAx] le one b₀)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := gridWithRatioPanels adjust ratioCap t e b₀ c d
    let k := e*i
    let b := b₀*g.frequencyPanels
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock k b c d (initialReference g.cutoff c d)) (num 3) (unit t) :=
  (cofinal_fourier_transform_with_residual adjust ratioCap t e b₀ c d i hGrow hi cap he hb₀ hc hd).andE₁

theorem cofinal_fourier_transform_prefix (adjust : PTm n → PTm n) (t e b₀ c d i : PTm n)
    (hGrow : Γ ⊢[PRAAx] le (grid t e b₀ c d).frequencyPanels (gridWithPanels adjust t e b₀ c d).frequencyPanels)
    (hi : Γ ⊢[PRAAx] le i (gridWithPanels adjust t e b₀ c d).frequencyPanels)
    (he : Γ ⊢[PRAAx] le one e) (hb₀ : Γ ⊢[PRAAx] le one b₀)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := gridWithPanels adjust t e b₀ c d
    let k := e*i
    let b := b₀*g.frequencyPanels
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock k b c d (initialReference g.cutoff c d)) (num 3) (unit t) :=
  cofinal_fourier_transform_ratio adjust e t e b₀ c d i hGrow hi
    (le_congr (Common.mul_one_right e) (.eqRefl _) (mul_le_mul_left e hb₀)) he hb₀ hc hd

#print axioms cofinal_fourier_transform_with_residual
#print axioms cofinal_fourier_transform_ratio

/-- The endpoint form uses the original grid schedule. -/
theorem cofinal_fourier_transform (t e b₀ c d : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hb₀ : Γ ⊢[PRAAx] le one b₀)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := grid t e b₀ c d
    let k := e*g.frequencyPanels
    let b := b₀*g.frequencyPanels
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock k b c d (initialReference g.cutoff c d)) (num 3) (unit t) :=
  cofinal_fourier_transform_prefix id t e b₀ c d (grid t e b₀ c d).frequencyPanels
    (le_refl _) (le_refl _) he hb₀ hc hd

#print axioms cofinal_fourier_transform_prefix

#print axioms cofinal_fourier_transform

end LeanProofs.IPRA.Analysis.GaussianFourierCofinalTransform
