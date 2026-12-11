import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenFejerShift
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyCancellation

/-! Read a translated even periodization at the original conductor.
The common Fourier mesh need only have a mode count divisible by that
conductor. Its clocks are independent of the residue. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenFejerCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianFourierFrequencyCancellation (weight_cancel)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierPeriodization (period periodBody pairedBody paired_at subst_rowData subst_period subst_data)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr)
open TwistThetaEvenFejerShift (synthesis_at)
open TwistThetaFejerCofinalInputs (head modes collar head_funded collar_funded far_funded)
open TwistThetaFejerFixedHead (headNorm)
open TwistThetaFejerGaussianGridFunding (grid_funded_at residue_address)
open TwistThetaFejerShiftedSpectrum (synthesis subst_synthesisData)
open TwistThetaOddFejerFunding (phaseClock)
open TwistThetaPeriodizedCofinalFourier (grid piClock panelMultiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem rescale_weight (q c d F u : PTm n) {i j : PTm n} (read : Γ ⊢[PRAAx] i ≐ j*u)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] weight q i (F*u) c d ≐ weight q j F c d := by
  refine Prf.eqTrans ?_ (weight_cancel q j F c d u hF hd hu)
  ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, read, .eqRefl (F*u), .eqRefl c, .eqRefl d] using [subst_weight]

theorem period_rescale (q c d F K r u : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le r F) :
    Γ ⊢[PRAAx] period q c d (F*u) K (r*u) ≐ period q c d F K r := by
  unfold period
  ipra_qsum_congr [_live] with [hF, hu, hd, hr] using [subst_rowData]
  ipra_scope k sh Δ shifting [q, c, d, F, r, u]
  let B := succ k*F'
  have within : Δ ⊢[PRAAx] le r' B := le_trans hr
    (le_congr (one_mul F') (.eqRefl _) (mul_le_mul_right F' (Common.one_le_succ k)))
  have bigger : Δ ⊢[PRAAx] le (r'*u') (succ k*(F'*u')) :=
    le_congr (.eqRefl _) (by unfold B; ipra_ring) (mul_le_mul_right u' within)
  have negative : Δ ⊢[PRAAx] monus (succ k*(F'*u')) (r'*u') ≐ monus B r'*u' := by
    have cut := eq_add_of_le within
    unfold B at cut ⊢
    ipra_lc -natEq (eq_add_of_le bigger)+𝔞 u'*natEq cut
  have positive : Δ ⊢[PRAAx] k*(F'*u')+r'*u' ≐ (k*F'+r')*u' := by ipra_ring
  exact (paired_at q' c' d' (F'*u') k (r'*u')).eqTrans
    ((qadd_congr (rescale_weight q' c' d' F' u' positive hF hu hd)
      (rescale_weight q' c' d' F' u' negative hF hu hd)).eqTrans (paired_at q' c' d' F' k r').eqSymm)

def precision (t P J c d : PTm n) : PTm n :=
  phasePrecisionFloor (phaseClock t P J (collar t c d) (headNorm (head t d) d))

private theorem translate (p t q P J c d K b : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le (modes t c d) J)
    (size : Γ ⊢[PRAAx] le J P) (length : Γ ⊢[PRAAx] le (head t d) K)
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit q))
    (clock : Γ ⊢[PRAAx] le (num 28*head t d*unit t) (unit q))
    (hp : Γ ⊢[PRAAx] le (precision t P J c d) p) (hb : Γ ⊢[PRAAx] lt b P) :
    Γ ⊢[PRAAx] distanceBounded (period q c d P K b)
      (synthesis periodBody p P J b (GaussianFourierPeriodization.data q c d P K)) (num 9) (unit t) := by
  let N := head t d
  let L := monus K N
  have shape : Γ ⊢[PRAAx] K ≐ N+L := eq_add_of_le length
  have hJ := le_trans (Common.one_le_succ _) hm
  have shifted := synthesis_at p q t P J c d N L (collar t c d) b
    (le_trans hJ size) hJ hc hd (Common.one_le_succ _) (Common.one_le_succ _) hb size hp
    (le_congr (congrMul (.eqRefl _) (congrMul shape shape)) (.eqRefl _) hour)
    (collar_funded t c d) clock (head_funded t c d hc) (le_trans (far_funded t c d) hm)
  have left : Γ ⊢[PRAAx] period q c d P K b ≐ period q c d P (N+L) b := by
    ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, shape, .eqRefl b] using [subst_period]
  let X := GaussianFourierPeriodization.data q c d P K
  let Y := GaussianFourierPeriodization.data q c d P (N+L)
  have data : Γ ⊢[PRAAx] X ≐ Y := congrPairT shape (.eqRefl _)
  have args : Γ ⊢[PRAAx] TwistThetaFejerShiftedSpectrum.synthesisData p P J b X ≐
      TwistThetaFejerShiftedSpectrum.synthesisData p P J b Y := by
    ipra_congr (TwistThetaFejerShiftedSpectrum.synthesisData (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl P, .eqRefl J, .eqRefl b, data] using [subst_synthesisData]
  have right : Γ ⊢[PRAAx] synthesis periodBody p P J b X ≐ synthesis periodBody p P J b Y :=
    GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _) args)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) shifted

theorem synthesis_at_residue (p t a F j c d x r : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] lt r F)
    (hm : Γ ⊢[PRAAx] le (modes t c d) (F*j))
    (ha : Γ ⊢[PRAAx] le (head t d+num 28*head t d*unit t) a) :
    let J := F*j
    let g := grid a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    let u := (g.spatialDenominator*g.spatialPanels)*j
    (Γ ⊢[PRAAx] le (precision t P J c d) p) →
    (Γ ⊢[PRAAx] P ≐ F*u ⋏ le one u ⋏ le J P ⋏ distanceBounded (period g.clock c d F g.height r)
      (synthesis periodBody p P J (r*u) (GaussianFourierPeriodization.data g.clock c d P g.height)) (num 9) (unit t)) := by
  intro J g P u hp
  have hJ := le_trans (Common.one_le_succ _) hm
  ipra_rcases grid_funded_at t a J (head t d) c d (piClock a J c d x) (panelMultiplier a J c d)
    hJ (Common.one_le_succ _) hd ha (le_refl _) as ⟨⟨⟨size, length⟩, hour, clock⟩, stride, _⟩
  ipra_rcases residue_address g.spatialDenominator g.spatialPanels F j r stride hj hr as ⟨eq, hu, address⟩
  have row : Γ ⊢[PRAAx] period g.clock c d P g.height (r*u) ≐ period g.clock c d F g.height r := by
    ipra_transport (period_rescale g.clock c d F g.height r u hF hu hd (le_of_lt hr)) with [eq.eqSymm]
      using [subst_period]
  exact .andI eq (.andI hu (.andI size (distance_congr row (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (translate p t g.clock P J c d g.height (r*u) hc hd hm size length hour clock hp address))))

#print axioms period_rescale
#print axioms synthesis_at_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenFejerCofinal
