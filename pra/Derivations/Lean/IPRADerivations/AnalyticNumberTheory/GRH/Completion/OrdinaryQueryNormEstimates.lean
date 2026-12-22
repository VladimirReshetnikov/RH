import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryNormReplication
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNetTest

/-! Sufficient estimates on a single determinant at a generated query. The supply guard gives the two positivity facts needed to compare the logarithmic and rounded prices. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend)
open TerminalDeterminantProduct (rank width steps logBound netTest powered_of_net)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)
open TerminalGainCopies (copies)
open TerminalRateClearing (denominator exact_scale)

variable {Γ : List (Fm PTm 1)}

variable (a : Request) (t B : PTm 1)

def normEstimates (R : ZB) (q P h r : PTm 1) (arch residual : ZT 1) :=
  let s := a.movingInputs
  let T := movingOrder t
  let k := P*h*r
  let J := repetitions a t B
  nonzero q ⋏ originalBounds a t B R q P h r ⋏
    logBound q (J*P) (denominator s cutoffCoordinate T B) arch ⋏
    netTest s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k)
      (copies R (J*h)) (succ (denominatorOf q)) arch residual

theorem witness_of_estimates (R : ZB) (q P h r : PTm 1) (arch residual : ZT 1) :
    [normEstimates a t B R q P h r arch residual,le one B,a.supplyGuard t] ⊢[PRAAx]
      (normWitness a t B R q P h).claim a t B (P*h*r) := by
  let s := a.movingInputs
  let T := movingOrder t
  let k := P*h*r
  let J := repetitions a t B
  let Δ := [normEstimates a t B R q P h r arch residual,le one B,a.supplyGuard t]
  have inputs : Δ ⊢[PRAAx] normEstimates a t B R q P h r arch residual := Prf.hyp0
  dsimp only [normEstimates] at inputs
  ipra_rcases inputs as ⟨nz,finite,log,net⟩
  have src := a.supply_sources t
  have places := a.supply_large t
  have hf := CenteredGeometricPrimeModelGuard.totient_positive _
    (SpreadWeightLogNear.far_cutoff_guards s _ T src.andE₁ src.andE₂ places).andE₂.andE₁
  have pos : Δ ⊢[PRAAx] le one B := Prf.hyp1
  have hd := (exact_scale s cutoffCoordinate T B src.andE₁.wk.wk src.andE₂.wk.wk places.wk.wk pos).andE₁
  exact witness_of_bounds a t B R q P h r nz finite
    (powered_of_net s T B (fieldDiscriminant s) (rank s T B k) (width s T B k)
      (steps s T B k) (copies R (J*h)) (succ (denominatorOf q)) q (J*P)
      arch residual hf.wk.wk hd log net)

def combinedNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard a.tailOrder) ![x] →
    ∃ (B : PTm 1) (R : ZB) (q P h r : PTm 1) (arch residual : ZT 1),
      le one B ∈ theory M x ∧ le one (P*h*r) ∈ theory M x ∧
      normEstimates a a.tailOrder B R q P h r arch residual ∈ theory M x

theorem witnesses_of_norms (y : PTm 1) (h : combinedNorms y) : determinantWitnesses y := by
  intro M x gen dom guard
  let a := (ordinary y).actual cutoff y
  obtain ⟨B,R,q,P,d,r,arch,residual,pos,rep,est⟩ := h M x gen dom guard
  have use := prepend est (prepend pos (prepend (dom.ordinary_supply y)
    (by simp [Uses] : Uses (theory M x) [])))
  exact ⟨B,P*d*r,pos,rep,normWitness a a.tailOrder B R q P d,
    close (maximal M x) use (witness_of_estimates a a.tailOrder B R q P d r arch residual)⟩

/-- The closed iPRA judgment that expresses ordinary RH. -/
abbrev RHDerivable := ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH

theorem rh_of_combined_norms_at_cutoff (h : combinedNorms cutoff) : RHDerivable :=
  rh_of_determinant_at_cutoff (witnesses_of_norms _ h)

theorem rh_of_combined_norms (first : combinedNorms cutoff) (_second : combinedNorms (two*cutoff)) :
    RHDerivable := rh_of_combined_norms_at_cutoff first

#print axioms witness_of_estimates
#print axioms witnesses_of_norms
#print axioms rh_of_combined_norms_at_cutoff
#print axioms rh_of_combined_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
