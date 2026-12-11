import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerShift

/-! Recover the literal odd periodization on the same grid that supplies
the cofinal odd Fourier coefficients. Every residue of a conductor is an
actual address when the mode cap is a multiple of the conductor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianFourierOddPeriodization (period periodBody subst_period)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFejerGaussianGridFunding (residue_address)
open TwistThetaFejerShiftedSpectrum (synthesis subst_synthesisData)
open TwistThetaOddFejerFunding (grid_funded head headRadius collar phaseClock modeFloor head_funded accuracyFloor panelFloor)
open TwistThetaOddFejerShift (synthesis_at)
open TwistThetaOddPeriodizedCofinalFourier (grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (t P J c d : PTm n) : PTm n :=
  phasePrecisionFloor (phaseClock t P J (collar t c d) (headRadius (head t d) d))

private theorem synthesis_congr (p q c d P J r : PTm n) {K K' : PTm n} (eq : Γ ⊢[PRAAx] K ≐ K') :
    Γ ⊢[PRAAx] synthesis periodBody p P J r (GaussianFourierOddPeriodization.data q c d P K) ≐
      synthesis periodBody p P J r (GaussianFourierOddPeriodization.data q c d P K') := by
  have entry : Γ ⊢[PRAAx] GaussianFourierOddPeriodization.data q c d P K ≐
      GaussianFourierOddPeriodization.data q c d P K' := congrPairT eq (.eqRefl _)
  have args : Γ ⊢[PRAAx] TwistThetaFejerShiftedSpectrum.synthesisData p P J r
      (GaussianFourierOddPeriodization.data q c d P K) ≐ TwistThetaFejerShiftedSpectrum.synthesisData p P J r
      (GaussianFourierOddPeriodization.data q c d P K') := by
    ipra_congr (TwistThetaFejerShiftedSpectrum.synthesisData (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl P, .eqRefl J, .eqRefl r, entry] using [subst_synthesisData]
  exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
    (GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _) args)

theorem synthesis_at_grid (p t a J c d x M r : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (modes : Γ ⊢[PRAAx] le (modeFloor t c d) J)
    (accuracy : Γ ⊢[PRAAx] le (accuracyFloor t J c d) a)
    (mesh : Γ ⊢[PRAAx] le (panelFloor t a J c d) M) :
    let g := grid M a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    (Γ ⊢[PRAAx] lt r P) → (Γ ⊢[PRAAx] le (precision t P J c d) p) →
    (Γ ⊢[PRAAx] distanceBounded (period g.clock c d P g.height r)
      (synthesis periodBody p P J r (GaussianFourierOddPeriodization.data g.clock c d P g.height)) (num 9) (unit t)) := by
  intro g P hr hp
  let K := g.height
  let q := g.clock
  let N := head t d
  let L := monus K N
  let H := collar t c d
  ipra_rcases grid_funded t a J c d x M hd modes accuracy mesh as ⟨hJ, size, range, _, _, hour, clock, _⟩
  have shape : Γ ⊢[PRAAx] K ≐ N+L := eq_add_of_le range
  have late : Γ ⊢[PRAAx] clockCost c K ≐ clockCost c (N+L) := by
    ipra_congr (clockCost (var 0) (var 1) : PTm 2) with [.eqRefl c, shape] using [subst_clockCost]
  have paid := synthesis_at p q t P J c d N L H r (le_trans hJ size) hJ hc hd
    (Common.one_le_succ _) (Common.one_le_succ _) hr size hp (le_congr late (.eqRefl _) hour) (le_succ_self _)
    clock (head_funded t c d hc) (le_trans (le_succ_self _) modes)
  have row : Γ ⊢[PRAAx] period q c d P K r ≐ period q c d P (N+L) r := by
    ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, shape, .eqRefl r] using [subst_period]
  exact distance_congr row.eqSymm (synthesis_congr p q c d P J r shape).eqSymm (.eqRefl _) (.eqRefl _) paid

/-- Choose the retained mode count as an exact multiple of the conductor
before computing any panel count. The same sample clocks work at every
residue and the shift is the unreduced physical address. -/
theorem synthesis_at_residue (p t a F j c d x M r : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] lt r F)
    (modes : Γ ⊢[PRAAx] le (modeFloor t c d) (F*j))
    (accuracy : Γ ⊢[PRAAx] le (accuracyFloor t (F*j) c d) a)
    (mesh : Γ ⊢[PRAAx] le (panelFloor t a (F*j) c d) M) :
    let J := F*j
    let g := grid M a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    let u := (g.spatialDenominator*g.spatialPanels)*j
    (Γ ⊢[PRAAx] le (precision t P J c d) p) →
    (Γ ⊢[PRAAx] P ≐ F*u ⋏ le one u ⋏ lt (r*u) P ⋏
      distanceBounded (period g.clock c d P g.height (r*u))
        (synthesis periodBody p P J (r*u) (GaussianFourierOddPeriodization.data g.clock c d P g.height)) (num 9) (unit t)) := by
  intro J g P u hp
  ipra_rcases grid_funded t a J c d x M hd modes accuracy mesh as ⟨_, _, _, stride, _⟩
  ipra_rcases residue_address g.spatialDenominator g.spatialPanels F j r stride hj hr as ⟨size, hu, address⟩
  exact .andI size (.andI hu (.andI address (synthesis_at_grid p t a J c d x M (r*u) hc hd modes accuracy mesh address hp)))

#print axioms synthesis_at_grid
#print axioms synthesis_at_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerCofinal
