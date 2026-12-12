import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionBoundedSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCap

/-! Price the complete real pole lists before constructing the initial
precision, the grid or the anchor. The free allowance L₀ permits further
lower bounds on the final precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open RHContourCorrectionProgram (radius)
open RHContourRealCap (size modelClock initialClock)
open RHContourRealPricing (minimum charge bound)
open ScheduleGuardsHorizon (final_le_horizon)

variable {Γ : List (Fm PTm 1)} (a : Data) (W D t F M A L₀ : PTm 1)

def width :=
  minimum modulus a.base.d a.base.w.J t F M (a.base.duration W D)+binaryLength A+
    a.base.l+a.base.precisionFloor t F a.U a.V one+L₀

def modelBound := bound (a.width W D t F M A L₀)
def cap := radius (a.modelBound W D t F M A L₀) A
def reserve := num 512*a.width W D t F M A L₀

private theorem width_bounds :
    let L := a.width W D t F M A L₀
    let c := a.cap W D t F M A L₀
    let P := a.level W D c t F (a.reserve W D t F M A L₀)
    Γ ⊢[PRAAx] le (num 32) L ⋏ le (minimum modulus a.base.d a.base.w.J t F M (a.base.duration W D)) L ⋏
      le A (bound L) ⋏ le L₀ P ⋏ le (num 512*L) P ⋏ le P (num 1024*L) := by
  intro L c P
  let N := minimum modulus a.base.d a.base.w.J t F M (a.base.duration W D)
  have need : Γ ⊢[PRAAx] le N L :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _)
      (le_trans (le_add_right _ _) (le_add_right _ _)))
  have low : Γ ⊢[PRAAx] le (num 32) L :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) need)
  have hA : Γ ⊢[PRAAx] le (binaryLength A) L :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _)
      (le_trans (le_add_right _ _) (le_add_right _ _)))
  have ha : Γ ⊢[PRAAx] le A (bound L) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (by ipra_le! with [hA]))
  have fee : Γ ⊢[PRAAx] le (a.base.finalFloor W D c) (num 256*L) :=
    RHContourRealPricing.program W a.base.w.E D L A ha low
  have lower : Γ ⊢[PRAAx] le (num 512*L) P := le_add_left _ _
  have last : Γ ⊢[PRAAx] le L₀ P :=
    le_trans (show Γ ⊢[PRAAx] le L₀ L from le_add_left _ _) (le_trans (by ipra_le!) lower)
  have sum : Γ ⊢[PRAAx] le (a.base.l+a.base.precisionFloor t F a.U a.V one) L := by
    ipra_le! using [L,width]
  have high : Γ ⊢[PRAAx] le P (num 1024*L) := by
    change Γ ⊢[PRAAx] le (a.base.l+a.base.finalFloor W D c+a.base.precisionFloor t F a.U a.V one+
      num 512*L) (num 1024*L)
    ipra_le! with [fee,sum]
  exact .andI low (.andI need (.andI ha (.andI last (.andI lower high))))

private theorem price_request (r : Request) (W D c P L t F M U V : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hF : Γ ⊢[PRAAx] le one F) (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le (r.finalFloor W D c) P)
    (hprec : Γ ⊢[PRAAx] le (r.precisionFloor t F U V one) P)
    (low : Γ ⊢[PRAAx] le (num 32) L)
    (need : Γ ⊢[PRAAx] le (minimum modulus r.d r.w.J t F M (r.duration W D)) L)
    (lower : Γ ⊢[PRAAx] le (num 512*L) P) (upper : Γ ⊢[PRAAx] le P (num 1024*L)) :
    let m := r.precision W D c P F U V one
    let p := r.initialDigits W D c P
    let R := r.realRegular t m
    let S := r.realTwisted t m
    Γ ⊢[PRAAx] le (size R S F M) (bound L) ⋏ le (modelClock R S F M) P ⋏
      le (initialClock R S F M (bound L)) p := by
  intro m p R S
  have past : Γ ⊢[PRAAx] le P p := final_le_horizon _ _ _ _ _ _
  have pos : Γ ⊢[PRAAx] le one p := le_trans (by ipra_le! with [low]) (le_trans lower past)
  have hm := (r.precisionPaid W D c P t F U V one hprec).andE₂.andE₁
  have raw : Γ ⊢[PRAAx] le (size R S F M) (charge modulus r.d r.w.J t F M*p) :=
    RHContourRealCap.linear _ _ _ _ _ _ _ _ (r.selected hN).andE₁ pos hm
  have enough := RHContourRealPricing.absorb (r.realGrid W D c P) c (r.duration W D) (var 0)
    P L (charge modulus r.d r.w.J t F M) hp upper need
  have sizeB := le_trans raw enough
  have clocks := RHContourRealCap.paid R S F M L hF hM low sizeB
  exact .andI sizeB (.andI (le_trans clocks.andE₁ lower)
    (le_trans clocks.andE₂ (le_trans lower past)))

theorem prices (κ : PTm 1) (hN : Γ ⊢[PRAAx] le (num 100) a.N)
    (hF : Γ ⊢[PRAAx] le one F) (hM : Γ ⊢[PRAAx] le one M) :
    let c := a.cap W D t F M A L₀
    let B := a.modelBound W D t F M A L₀
    let P₀ := a.reserve W D t F M A L₀
    let r := a.request W D c t F P₀ κ
    let P := a.level W D c t F P₀
    let m := r.precision W D c P F a.U a.V one
    let p := r.initialDigits W D c P
    let R := r.realRegular t m
    let S := r.realTwisted t m
    Γ ⊢[PRAAx] le L₀ P ⋏ le (RHContourCorrectionProgram.floor A) P ⋏
      le (size R S F M) B ⋏ le (modelClock R S F M) P ⋏ le (initialClock R S F M B) p := by
  intro c B P₀ r P m p R S
  let L := a.width W D t F M A L₀
  ipra_rcases a.width_bounds (Γ := Γ) W D t F M A L₀ as ⟨low,need,ha,last,lower,upper⟩
  have start := a.floors (Γ := Γ) W D c t F P₀ κ r.extra r.p
  have rate : Γ ⊢[PRAAx] le (minimum modulus r.d r.w.J t F M (r.duration W D)) L := by
    obtain ⟨j,C,E,d⟩ := a.base.sameFrame r rfl rfl
    rw [Request.duration,j,C,E,d]
    exact need
  exact .andI last (.andI (le_trans (RHContourRealCap.correction _ _ ha low) lower)
    (price_request r W D c P L t F M a.U a.V hN hF hM start.andE₂.andE₁ start.andE₂.andE₂.andE₁
      low rate lower upper))

#print axioms prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data
