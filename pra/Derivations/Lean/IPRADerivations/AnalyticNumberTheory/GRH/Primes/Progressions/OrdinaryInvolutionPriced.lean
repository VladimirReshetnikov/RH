import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActualOpening
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealGuards

/-! Instantiate the real path clocks. The integer cut at 2^j fits
inside the first window by construction. The extra precision L₀
can be chosen before any anchor or Taylor table is evaluated. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open PoleSumChart (polarApart polarCap)
open RHContourAnchorClearance (separation)
open RHContourAnchorPayment (padding)
open RHContourChartPoles (pole)
open RHContourCorrectionPrefix (cap)
open RHContourRealCentre (point)
open RHContourRealPath (scale)
open ScheduleGuardsHorizon (final_le_horizon)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)}

private theorem level_le_window (r : Request) (W D c P t F : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hw : Γ ⊢[PRAAx] le two W) (hd : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (r.w.E*D))
    (h : Γ ⊢[PRAAx] le (r.realFloor t F) P) :
    Γ ⊢[PRAAx] le P (r.initialLevel W D c P) := by
  let p := r.initialDigits W D c P
  let B := RHContourInitialStages.factor modulus r.d r.w.J F *
    RHContourInitialStages.ceiling modulus r.d r.w.J t
  have hp : Γ ⊢[PRAAx] le P p := final_le_horizon _ _ _ _ _ _
  have hf : Γ ⊢[PRAAx] le (RHContourInitialLevel.floor modulus B) (num 4*p) :=
    le_trans h (le_trans hp (by ipra_le!))
  exact (RHContourInitialLevel.paid (r.realGrid W D c P) c modulus (r.duration W D) P (var 0)
    W r.w.C r.w.E D P zero B (r.initialPath W D c P hN hw hd) hw room (le_refl _) hf
    (zero_le _)).andE₁

variable (N y A W D t F j L₀ : PTm 1)

def pricedBound :=
  let a := basis N y A
  let u := padding modulus a.base.d a.base.w.J + t
  a.modelBound W D u F (a.modelWeight F) (cap j a.U a.V) (j+L₀)

def priced : Parameters :=
  let a := basis N y A
  let u := padding modulus a.base.d a.base.w.J + t
  let C := cap j a.U a.V
  let M := a.modelWeight F
  ⟨W,D,a.cap W D u F M C (j+L₀),t,F,a.reserve W D u F M C (j+L₀),A⟩

theorem priced_opening
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hw : Γ ⊢[PRAAx] le two W) (hd : Γ ⊢[PRAAx] le one D) :
    let a := basis N y A
    let M := a.modelWeight F
    let s := priced N y A W D t F j L₀
    let B := pricedBound N y A W D t F j L₀
    let r := s.actual N y
    let u := s.stage N y
    let P := s.level N y
    let m := s.precision N y
    let R := r.realRegular u m
    let S := r.realTwisted u m
    let r₀ := chartOrigin r.w.J
    let z := point r.w.J W r.w.E D zero
    let p := r.initialDigits W D s.c P
    let C := cap j a.U a.V
    (Γ ⊢[PRAAx] le (num 128) (a.base.w.E*D)) →
    (Γ ⊢[PRAAx] le (separation modulus a.base.d a.base.w.J) F) →
    (Γ ⊢[PRAAx] le (one*num 128*(two*F)) (scale W a.base.w.E D)) →
    (Γ ⊢[PRAAx] s.integers N y j) →
    (Γ ⊢[PRAAx] polarApart (pole r.w.J r.w.C r.w.E) r₀ R S z one F) →
    (Γ ⊢[PRAAx] r.observed W D s.c P (s.germ N y j) zero p ⋏
      r.correctedGuards W D s.c P u m (s.boundary N y j) C B F M (num 3*F) (polarCap R S F M) ⋏
      factorsApart R (chartOne r₀) one F ⋏ factorsApart S (chartOne r₀) one F ⋏
      le j (r.initialLevel W D s.c P) ⋏ le L₀ P) := by
  intro a M s B r u P m R S r₀ z p C room hf wide bounds far
  let κ := a.centre W D s.c u F s.P₀
  have hu : Γ ⊢[PRAAx] le (padding modulus a.base.d a.base.w.J) u := le_add_right _ _
  have hK : Γ ⊢[PRAAx] GaussianRationalMetric.bounded a.K a.U one := barrier.andE₂
  ipra_rcases a.guards W D u F C (j+L₀) κ hN hK (le_trans Common.one_le_two hw) hd hu hf wide
    as ⟨extra,budget,hp,hr,hs,model⟩
  have floor : Γ ⊢[PRAAx] le (r.realFloor u F) P :=
    le_trans (le_add_right _ _) (a.floors W D s.c u F s.P₀ κ r.extra r.p).andE₂.andE₂.andE₁
  have fits : Γ ⊢[PRAAx] le (num 128) (r.w.E*D) := by
    rw [(a.base.sameFrame r rfl rfl).2.2.1]
    exact room
  have hj := le_trans (le_trans (le_add_right _ _) extra)
    (level_le_window r W D s.c P u F hN hw hd fits floor)
  have start := s.opening N y j B M (num 3*F) (polarCap R S F M) hN hw hd bounds room hj
    budget (.eqRefl _) far hr hs model hp
  exact .andI start.andE₁ (.andI start.andE₂ (.andI hr (.andI hs (.andI hj
    (le_trans (le_add_left _ _) extra)))))

#print axioms priced_opening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
