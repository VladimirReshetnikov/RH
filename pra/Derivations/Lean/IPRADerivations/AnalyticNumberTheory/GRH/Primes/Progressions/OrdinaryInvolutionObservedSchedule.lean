import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealSchedule

/-! Read the ordinary polynomial envelope directly from the final
observation. Only the value at the centre enters the bound, so the
terminal allowance need not pay for the entire local disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open DecayGridConcrete (scalarAt_var)
open FinitePolePilotIteration (stageObservation)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen argumentBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RHContourEnvelope (covers)
open RHContourMellinSlacks (slacks weights_of_slacks)
open RHContourRealBound (windows mass_of_centre)
open RHContourRealClocks (largest)
open RHContourRealCover (contains same_sum)
open RHContourRealShares (shares signs natural_factor)
open RHContourRealWeights (body)
open RHContourShiftContinuation (degree)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P : PTm 1)

def finalValue (G : PTm 3) (T P A : PTm 1) :=
  let Z := inst3 G T P (var 0)
  let d := inst3 degreeProgram T P (var 0)
  (length Z ≐ succ d) ⋏ canonicalCoefficients Z d (succ d) ⋏ bounded (evaluate Z qzero) A one

def terminalTest (g : Grid) (G : PTm 3) (A : PTm 1) :=
  let h := r.realGrid W D c P
  let T := r.duration W D
  finalValue G T P A ⋏
    stageObservation (body h (r.majorant g)) (argumentBody (stageGrid h))
      (windows h c) degreeProgram G T P (var 0)

theorem scheduled_observed (R : PTm 1) (g : Grid) (G : PTm 3) (A : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hR : Γ ⊢[PRAAx] le R (RHContourShortCosts.weight r.C r.l))
    (cap : Γ ⊢[PRAAx] le (two*(one+A)+one) r.B)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (hl : Γ ⊢[PRAAx] le r.l P) (hp : Γ ⊢[PRAAx] le r.accuracy r.p)
    (hP : Γ ⊢[PRAAx] le (r.finalFloor W D c) P)
    (hk : Γ ⊢[PRAAx] le (r.kernelFloor W D c P) r.p)
    (rows : Γ ⊢[PRAAx] slacks r.grid (shares g) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      R r.payload)
    (test : Γ ⊢[PRAAx] r.terminalTest W D c P g G A) :
    Γ ⊢[PRAAx] r.rule.covers r.N r.y := by
  let h := r.realGrid W D c P
  let T := r.duration W D
  let a := scalarAt r.grid.gridClock x
  let μ := r.majorant g
  let y : PTm 1 := var 0
  have bounds := r.rule.geometry r.N r.y hN
  have hE : Γ ⊢[PRAAx] le one r.w.E := bounds.andE₁
  have route := RHContourRealProgram.route W r.w.E D c T P a r.p r.w.C hw hE hd bounds.andE₂.andE₂.andE₁
  have clocks := RHContourRealProgram.funded W r.w.E D c T P a r.p hw hE hd hP hk
  have mesh : Γ ⊢[PRAAx] nodeDen r.grid x ≐ nodeDen h y := by
    unfold nodeDen y
    rw [scalarAt_var]
    exact .eqRefl _
  have off : Γ ⊢[PRAAx] scalarAt r.grid.offset x ≐ scalarAt h.offset y := by
    unfold y
    rw [scalarAt_var]
    change Γ ⊢[PRAAx] scalarAt zero x ≐ zero
    simp only [scalarAt,PTm.subst_zero]
    exact .eqRefl _
  have clock : Γ ⊢[PRAAx] r.p ≐ scalarAt h.kernelClock y := by
    unfold y
    rw [scalarAt_var]
    exact .eqRefl _
  have pos : Γ ⊢[PRAAx] positiveTerms μ (largest h c T P y) y := by
    unfold μ y
    rw [majorant,RHContourRealIndex.positive]
    exact signs g _ x r.p r.w.C r.w.E r.K r.κ r.w.f hK hκ
      (natural_factor (GeneratedExponentTables.count modulus))
  have signed : Γ ⊢[PRAAx] slacks r.grid μ r.count x r.p r.w.C r.w.E r.K r.κ r.w.f R y := by
    unfold μ y
    rw [majorant,RHContourRealIndex.compare]
    exact rows
  have enough := contains r.grid h c T P r.l x y mesh
    route.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ clocks.andE₁.andE₂.andE₂.andE₁ hl
  have last := test.andE₁
  have real := mass_of_centre h μ c G r.count y W r.w.C r.w.E D P A route pos
    last.andE₁ last.andE₂.andE₁ last.andE₂.andE₂ enough test.andE₂
  have paid := r.paid R hN hc hR
  have contour := RHContourMellinDomination.contour r.grid μ r.w.J r.w.H r.count x
    (degree r.w r.plan.B) r.l r.accuracy r.p r.w.C r.w.E r.K r.κ r.w.f R y _ paid.andE₁ hp hE
    (weights_of_slacks _ _ _ _ _ _ _ _ _ _ _ _ signed) paid.andE₂.andE₂.andE₁
    (bound_congr (same_sum r.grid h μ r.count x r.p r.w.C r.w.E y mesh off clock).eqSymm
      (.eqRefl _) (.eqRefl _) real)
  have enlarge (J C E H Q A B : PTm 1)
      (h : Γ ⊢[PRAAx] covers J C E H Q A) (hAB : Γ ⊢[PRAAx] le A B) :
      Γ ⊢[PRAAx] covers J C E H Q B := by
    unfold covers
    ipra_enter [hz,low] with [hAB]
    ipra_radius_mono ((h.allOpen.wk.wk.impE hz).impE low)
    exact hAB
  exact r.cover (enlarge _ _ _ _ _ _ _ contour cap)

#print axioms scheduled_observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
