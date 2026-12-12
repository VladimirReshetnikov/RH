import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialProfile
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowBound

/-! Pay for the initial real Taylor expansion and the signed sum.
The digit count absorbs the mass of one mesh length per block, so
neither the degree nor the observation budget depends on the mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialCosts

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalL1 (baseBound)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourInitialPrime (count count_eq)
open RHContourInitialProduct (cost)
open RHContourInitialProfile (cutoff cap charge reserve barrier)
open RHContourInitialTransfer (source funded)
open RHContourMellinGrid (ready bits)
open RHContourMellinTaylor (order)
open RHContourRealHorizon (tall)
open RHContourRealShares (rows)
open RHContourRowBound (size constant all_rows)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (numeratorOf)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (k K κ : PTm n) := constant K κ*cutoff k
def digits (k m K κ : PTm n) := m+binaryLength (unit k*(weight k K κ*cost one (succ k)))
def degree (k m K κ d : PTm n) := d+order one (succ k) (digits k m K κ)
def mesh (k m K κ : PTm n) := reserve k m+digits k m K κ
def kernel (k m K κ : PTm n) := barrier k m+RHContourMellinPayment.cost one (succ k) (digits k m K κ)

ipra_subst weight [constant,RHContourRowBound.amount,size,positivePart,numeratorOf,baseBound]
ipra_subst digits
ipra_subst degree
ipra_subst mesh
ipra_subst kernel

theorem budget (h : Grid) (y k m K κ : PTm n) :
    Γ ⊢[PRAAx] le (panels h (cutoff k) y*(weight k K κ*cost one (succ k))*unit m)
      (nodeDen h y*unit (digits k m K κ)) := by
  let R := weight k K κ*cost one (succ k)
  have bound := charge (Γ := Γ) (unit k*R) m (digits k m K κ) (le_refl _)
  refine le_congr ?_ (.eqRefl _) (mul_le_mul_left (nodeDen h y) bound)
  unfold cutoff
  ipra_rw [count_eq]
  unfold count R
  ipra_ring

theorem real (g : Grid) (x N k m K κ d : PTm n)
    (len : Γ ⊢[PRAAx] N ≐ count g k x)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (height : Γ ⊢[PRAAx] tall g N x)
    (logs : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+kernel k m K κ) (scalarAt g.logClock x)) :
    Γ ⊢[PRAAx] ready g N x (degree k m K κ d) one (succ k) (digits k m K κ) := by
  have nodes : Γ ⊢[PRAAx] nodeNum g N x ≐ cutoff k*nodeDen g x := by
    unfold nodeNum cutoff
    ipra_rw [off,len]
    unfold count
    ipra_ring
  have late := le_trans (le_add_right _ _) logs
  have bitsPaid : Γ ⊢[PRAAx] le (RHContourMellinPayment.cost one (succ k) (digits k m K κ))
      (bits g x) := by ipra_le! with [logs,eq_add_of_le late] using [bits,kernel]
  have horizon := RHContourRealHorizon.logarithms g N N x (le_refl _) height
  exact .andI (le_congr nodes.eqSymm (.eqRefl _) (mul_le_mul_right _ (cap k)))
    (.andI horizon (.andI (RHContourMellinPayment.paid _ _ _ _ bitsPaid) (le_add_left _ _)))

theorem signed (h : Grid) (y k L m p C E K κ f : PTm n)
    (src : Γ ⊢[PRAAx] source h k y L m)
    (hE : Γ ⊢[PRAAx] le one E) (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one) :
    let N := panels h (cutoff k) y
    Γ ⊢[PRAAx] rows h N y p C E K κ f (weight k K κ) ⋏
      le (meshScale h y*(nodeNum h N y+nodeDen h y)) (scalarAt h.source.horizon y) := by
  intro N
  have grid := funded h k y L m src
  have horizon := grid.andE₂.andE₂.andE₂.andE₁.andE₂.andE₁
  unfold source at src
  ipra_rcases src as ⟨off,cut,_,meshEq,hH,_⟩
  have hM := le_congr (.eqRefl _) meshEq.eqSymm
    (Common.one_le_mul _ _ (by ipra_pos) (unit_positive _))
  have room := le_trans (mul_le_mul_left _ (unit_monotone
    (mul_le_mul_left two (mul_le_mul_left two cut)))) hH
  refine .andI (all_rows h y p C E K κ f (cutoff k) (Common.one_le_succ _) hE hf hM room off) ?_
  have eq := count_eq (Γ := Γ) h k y
  unfold N cutoff
  ipra_rw [eq]
  exact horizon

#print axioms budget
#print axioms real
#print axioms signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialCosts
