import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinSample

/-! Choose the precision of the analytic comparisons before constructing
the grid. The requested accuracy adds a fixed number of digits to the
seed precision, even after paying the weight of the starting disk. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RHContourMellinSample (demand)
open RHContourQueryMesh (mesh coefficient)
open RHContourShiftContinuation (seedPrecision)
open RHContourTaylorPayment (scale)
open RHContourWindow (Window)
open RHContourWindowWeight (cost)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def overhead (J H f A T : PTm n) :=
  binaryLength ((A+T)*(num 4*cost J H f (chartOrigin J)))+num 6

def digits (J H f A T p : PTm n) := overhead J H f A T+p

def slope (S J H f A T : PTm n) := coefficient S (succ (overhead J H f A T))

ipra_subst overhead
ipra_subst digits
ipra_subst slope

theorem large (J H f A T p : PTm n) :
    Γ ⊢[PRAAx] le (num 6) (digits J H f A T p) :=
  le_trans (le_add_left _ _) (le_add_right _ _)

theorem paid (J H f A T p : PTm n) :
    Γ ⊢[PRAAx] le ((A+T)*demand J H f p) (unit (digits J H f A T p)) := by
  let c := (A+T)*(num 4*cost J H f (chartOrigin J))
  have h : Γ ⊢[PRAAx] le (binaryLength c+succ (succ p)) (digits J H f A T p) := by
    ipra_le! using [digits,overhead,c]
  refine le_trans ?_ (unit_monotone h)
  refine le_congr ?_ (pw_add two _ _).eqSymm
    (mul_le_mul_right (unit (succ (succ p))) (binary_length_correct c).andE₁)
  unfold c demand RHContourLaplaceSeed.denominator
  ipra_ring

theorem mesh_paid (w : Window n) (B A T : PTm n) (hS : Γ ⊢[PRAAx] le one w.S) :
    let r := succ (digits w.J w.H w.f A T (seedPrecision w B))
    Γ ⊢[PRAAx] le (binaryLength (mesh w B)+r) (slope w.S w.J w.H w.f A T*scale w B) := by
  intro r
  let t := overhead w.J w.H w.f A T
  have hs : Γ ⊢[PRAAx] le one (scale w B) := le_add_left _ _
  exact RHContourQueryMesh.paid w B (succ t) r hS
    (by ipra_le! with [mul_le_mul_left t hs] using [r,digits,scale,t])

#print axioms large
#print axioms paid
#print axioms mesh_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryPrecision
