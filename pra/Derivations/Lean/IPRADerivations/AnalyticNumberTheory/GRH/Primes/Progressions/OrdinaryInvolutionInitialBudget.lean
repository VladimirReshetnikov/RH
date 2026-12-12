import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialPaid
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryVertices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialStages
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialBudget

/-! Choose the real split, then the rounding denominator and grid
refinement. Neither the terminal precision nor the real split uses
the final panel width or the kernel clock. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourInitialCosts (mesh kernel)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RHContourInitialBudget (input)
open RHContourInitialFunding (reserve)
open RHContourInitialStages (stage amount)
open RHContourInitialTails (denominator fine)
open RHContourQuery (lift)
open ScheduleGuardsHorizon (final_le_horizon)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t F m : PTm 1)

def realStage := stage modulus r.d r.w.J t m
def realFloor := RHContourInitialStages.floor modulus r.d r.w.J t F
def realCost := amount modulus r.d r.w.J (r.realStage t m) F

def initialReserve :=
  let k := r.initialLevel W D c P
  mesh k (succ m) r.K r.κ+reserve modulus k (r.l+succ k) m (r.realCost t F m)

def initialKernel := kernel (r.initialLevel W D c P) (succ m) r.K r.κ

def initialTests (U H : PTm 1) :=
  let g := r.realGrid W D c P
  let k := r.initialLevel W D c P
  let L := r.l+succ k
  let h := r.longGrid L
  let u := r.realStage t m
  let A := r.realCost t F m
  let R := denominator k L m A
  let obs := lift (r.initialClock k L m A)
  PrimeRemainderCenterName.source modulus r.d ⋏ le t u ⋏
    input g h r.payload obs (var 0) x modulus r.d r.w.J k L m u (unit u) r.p W r.w.C r.w.E D
      r.K r.κ U H R F

theorem initialBudget (U H : PTm 1)
    (hK : Γ ⊢[PRAAx] bounded r.K U one) (hκ : Γ ⊢[PRAAx] bounded r.κ H one)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hw : Γ ⊢[PRAAx] le two W) (hd : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (r.w.E*D))
    (hl : Γ ⊢[PRAAx] le r.l P) (hf : Γ ⊢[PRAAx] le (r.realFloor t F) P)
    (hm : Γ ⊢[PRAAx] le (num 6) m)
    (hm' : Γ ⊢[PRAAx] le m (num 12*r.initialDigits W D c P))
    (he : Γ ⊢[PRAAx] le (r.initialReserve W D c P t F m) r.extra)
    (hp : Γ ⊢[PRAAx] le (r.initialKernel W D c P m) r.p) :
    Γ ⊢[PRAAx] r.initialTests W D c P t F m U H := by
  let g := r.realGrid W D c P
  let k := r.initialLevel W D c P
  let L := r.l+succ k
  let A := r.realCost t F m
  let p := r.initialDigits W D c P
  have src := r.selected hN
  have path := r.initialPath W D c P hN hw hd
  have hP : Γ ⊢[PRAAx] le P p := final_le_horizon _ _ _ _ _ _
  have ha := RHContourInitialStages.paid modulus r.d r.w.J t F m p src.andE₁ hm' (le_trans hf hP)
  have lengths := RHContourInitialLevel.paid g c modulus (r.duration W D) P (var 0) W
    r.w.C r.w.E D r.l m A path hw room hl ha hm'
  ipra_rcases lengths as ⟨short,large,lower⟩
  have hL : Γ ⊢[PRAAx] le (succ k) L := le_add_left _ _
  have hr : Γ ⊢[PRAAx] le (reserve modulus k L m A) r.extra := le_trans (le_add_left _ _) he
  have clocks := r.initialClocks k L m A hL (add_le_add_right _ short) large hr
  have window := r.initialGuardsOfBounds W D c P L (succ m) U H hK hκ path hw room hL lower
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hr)))
    (le_trans (le_add_right _ _) he) hp
  have stages := RHContourInitialStages.ready modulus r.d r.w.J t m src.andE₁ hm
  have read := r.long_read (Γ := Γ) L
  exact .andI src (.andI stages.andE₁ (.andI window (.andI clocks
    (.andI stages.andE₂ (.andI read.andE₁ (.andI read.andE₂.andE₁ (fine k L m A)))))))

def precisionFloor (U H T : PTm 1) :=
  r.realFloor t F + binaryLength (RHContourInitialBudget.cost modulus r.d r.w.J U H T F)

def precision (U H T : PTm 1) :=
  binaryLength (RHContourInitialBudget.cost modulus r.d r.w.J U H T F)+(r.initialDigits W D c P+two)

theorem precisionPaid (U H T : PTm 1)
    (hf : Γ ⊢[PRAAx] le (r.precisionFloor t F U H T) P) :
    let p := r.initialDigits W D c P
    let m := r.precision W D c P F U H T
    let B := RHContourInitialBudget.cost modulus r.d r.w.J U H T F
    Γ ⊢[PRAAx] le (num 6) m ⋏ le m (num 12*p) ⋏ le (B*unit (p+two)) (unit m) := by
  intro p m B
  have hP : Γ ⊢[PRAAx] le P p := final_le_horizon _ _ _ _ _ _
  have bits : Γ ⊢[PRAAx] le (binaryLength B) p := le_trans (le_add_left _ _) (le_trans hf hP)
  have pos : Γ ⊢[PRAAx] le (num 41) p := le_trans (le_add_left _ _)
    (le_trans (le_add_right _ _) (le_trans hf hP))
  change Γ ⊢[PRAAx] le (num 6) (binaryLength B+(p+two)) ⋏
    le (binaryLength B+(p+two)) (num 12*p) ⋏ _
  exact .andI (by ipra_le! with [pos]) (.andI (by ipra_le! with [bits,pos])
    (le_congr (.eqRefl _) (pw_add two _ _).eqSymm
      (mul_le_mul_right _ (binary_length_correct _).andE₁)))

#print axioms initialBudget
#print axioms precisionPaid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
