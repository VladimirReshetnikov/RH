import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailParameters

/-! Raise the two clocks after fixing the real split and cutoff.
The mesh reserve only enters the panel width. The kernel reserve
also pays the positive tail on the longest window. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 3700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleAssembly (initialDemand)
open ChartRecentringGuard (constantCap)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t F U H T : PTm 1)

def withClocks (e p : PTm 1) : Request := { r with extra := e, p := p }

private theorem shape (e p : PTm 1) :
    let s := r.withClocks e p
    s.w = r.w ∧ s.d = r.d ∧ s.l = r.l := by
  simp only [l,b,m,w,plan,initial,frame,d,withClocks,and_self]

private theorem shiftCost (g h : Grid) (u : g.shiftNumerator = h.shiftNumerator)
    (d : g.shiftDenominator = h.shiftDenominator) :
    RHContourRealClocks.extra g c = RHContourRealClocks.extra h c := by
  simp only [RHContourRealClocks.extra,SlackScheduleProgram.taylorSlack,
    SlackScheduleProgram.slackOffset,SlackScheduleProgram.shiftCeil,ActualScheduleFamily.stageGrid,u,d]

private theorem clocks (g h : Grid) (T T' : PTm 1) (u : g.shiftNumerator = h.shiftNumerator)
    (d : g.shiftDenominator = h.shiftDenominator) (e : T = T') :
    RHContourRealLength.level g c T P (var 0) = RHContourRealLength.level h c T' P (var 0 : PTm 1) ∧
    initialDemand (constantCap c) (RHContourRealClocks.extra g c) T P (var 0) =
      initialDemand (constantCap c) (RHContourRealClocks.extra h c) T' P (var 0 : PTm 1) := by
  have cost := shiftCost c g h u d
  exact ⟨by simp only [RHContourRealLength.level,ActualScheduleFamily.baseDoublings,u,d,cost,e],
    by rw [cost,e]⟩

private theorem shiftRead (E T v a : PTm 1) :
    let g := RHContourRealProgram.grid W E D c T P v a
    g.shiftNumerator = one ∧ g.shiftDenominator = RHContourRealPath.scale W E D := ⟨rfl,rfl⟩

theorem sameLevels (s : Request) (hC : s.w.C = r.w.C) (hE : s.w.E = r.w.E) :
    s.initialLevel W D c P = r.initialLevel W D c P ∧
    s.initialDigits W D c P = r.initialDigits W D c P := by
  have dur : s.duration W D = r.duration W D := by unfold duration; rw [hC,hE]
  have a := shiftRead W D c P s.w.E (s.duration W D)
    (SignedGammaWindowSelection.Grid.scalarAt s.grid.gridClock x) s.p
  have b := shiftRead W D c P r.w.E (r.duration W D)
    (SignedGammaWindowSelection.Grid.scalarAt r.grid.gridClock x) r.p
  have scale := congrArg (fun E => RHContourRealPath.scale W E D) hE
  exact clocks c P (s.realGrid W D c P) (r.realGrid W D c P) (s.duration W D) (r.duration W D)
    (a.1.trans b.1.symm) (a.2.trans (scale.trans b.2.symm)) dur

private theorem levels (e p : PTm 1) :
    let s := r.withClocks e p
    s.initialLevel W D c P = r.initialLevel W D c P ∧
    s.initialDigits W D c P = r.initialDigits W D c P :=
  r.sameLevels W D c P _ (congrArg RHContourWindow.Window.C (shape r e p).1)
    (congrArg RHContourWindow.Window.E (shape r e p).1)

/-- State independence at arbitrary clock values before substituting
the larger expressions computed from the original request. -/
theorem sameLength (e p : PTm 1) :
    (r.withClocks e p).initialLength W D c P = r.initialLength W D c P :=
  congrArg₂ (fun x y => x+succ y) (shape r e p).2.2 (levels r W D c P e p).1

theorem sameDigits (e p : PTm 1) :
    (r.withClocks e p).initialDigits W D c P = r.initialDigits W D c P :=
  (levels r W D c P e p).2

theorem samePrecision (e p : PTm 1) :
    (r.withClocks e p).precision W D c P F U H T = r.precision W D c P F U H T := by
  simp only [precision,sameDigits,(shape r e p).1,(shape r e p).2.1]

theorem sameReserve (m e p : PTm 1) :
    (r.withClocks e p).initialReserve W D c P t F m = r.initialReserve W D c P t F m := by
  simp only [initialReserve,realCost,realStage,(levels r W D c P e p).1,(shape r e p).2.2,
    (shape r e p).1,(shape r e p).2.1]
  rfl

theorem sameKernel (m e p : PTm 1) :
    (r.withClocks e p).initialKernel W D c P m = r.initialKernel W D c P m := by
  simp only [initialKernel,(levels r W D c P e p).1]
  rfl

def withInitial :=
  let m := r.precision W D c P F U H T
  let L := r.initialLength W D c P
  r.withClocks (r.extra+r.initialReserve W D c P t F m)
    (r.p+r.initialKernel W D c P m+RHContourTailParameters.precision L)

theorem funded :
    let s := r.withInitial W D c P t F U H T
    let m := s.precision W D c P F U H T
    Γ ⊢[PRAAx] le r.extra s.extra ⋏ le r.p s.p ⋏
      le (s.initialReserve W D c P t F m) s.extra ⋏
      le (s.initialKernel W D c P m) s.p ⋏
      le (RHContourTailParameters.precision (s.initialLength W D c P)) s.p := by
  simp only [withInitial,samePrecision,sameReserve,sameKernel,sameLength]
  exact .andI (le_add_right _ _) (.andI (le_trans (le_add_right _ _) (le_add_right _ _))
    (.andI (le_add_left _ _) (.andI (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _))))

theorem choose (hK : Γ ⊢[PRAAx] bounded r.K U one) (hκ : Γ ⊢[PRAAx] bounded r.κ H one)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hw : Γ ⊢[PRAAx] le two W) (hd : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (r.w.E*D))
    (hl : Γ ⊢[PRAAx] le r.l P) (hf : Γ ⊢[PRAAx] le (r.precisionFloor t F U H T) P) :
    let s := r.withInitial W D c P t F U H T
    let p := s.initialDigits W D c P
    let m := s.precision W D c P F U H T
    let B := RHContourInitialBudget.cost modulus s.d s.w.J U H T F
    Γ ⊢[PRAAx] s.initialTests W D c P t F m U H ⋏ le (B*unit (p+two)) (unit m) ⋏
      le (RHContourTailParameters.precision (s.initialLength W D c P)) s.p := by
  intro s p m B
  ipra_rcases r.funded (Γ := Γ) W D c P t F U H T as ⟨_,_,he,hp,ht⟩
  ipra_rcases s.precisionPaid W D c P t F U H T hf as ⟨hm,hi,enough⟩
  exact .andI (s.initialBudget W D c P t F m U H hK hκ hN hw hd room hl
    (le_trans (le_add_right _ _) hf) hm hi he hp) (.andI enough ht)

#print axioms funded
#print axioms choose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
