import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantReplication

/-! Pass from a determinant of its own rank and norm degree to the ordinary query witness. Only the local tests use the original rank. The powered archimedean bound uses the computed dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (factor rank width steps correctedVolume powerBound width_covers)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalJoinNearBound (rankFraction baseLogDen)
open TerminalRateClearing (denominator)
open TerminalSourceCredit (count)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

variable (a : Request) (t B : PTm 1)

def repetitions :=
  factor a.movingInputs (movingOrder t) *
    baseLogDen a.movingInputs cutoffCoordinate (movingOrder t) B

def normWitness (R : ZB) (q P h : PTm 1) : DeterminantWitness :=
  let J := repetitions a t B
  .norm (copies R (J*h)) q (J*P)

def originalBounds (R : ZB) (q P h r : PTm 1) :=
  let s := a.movingInputs
  let T := movingOrder t
  let z := data s cutoffCoordinate T B (fieldPrime s T)
  let N := count z+succ (denominatorOf q)
  TerminalCorrectedGain.tests (copiesAt z r) R P q P h N N (var 0)

def poweredBound (R : ZB) (q P h r : PTm 1) :=
  let s := a.movingInputs
  let T := movingOrder t
  let J := repetitions a t B
  let k := P*h*r
  let u := correctedVolume s T B (fieldDiscriminant s) (rank s T B k) (width s T B k)
    (steps s T B k) (copies R (J*h)) (succ (denominatorOf q))
  powerBound q (J*P) (denominator s cutoffCoordinate T B) u

theorem witness_of_bounds (R : ZB) (q P h r : PTm 1)
    (nz : Γ ⊢[PRAAx] nonzero q)
    (finite : Γ ⊢[PRAAx] originalBounds a t B R q P h r)
    (arch : Γ ⊢[PRAAx] poweredBound a t B R q P h r) :
    Γ ⊢[PRAAx] (normWitness a t B R q P h).claim a t B (P*h*r) := by
  let s := a.movingInputs
  let T := movingOrder t
  let z := data s cutoffCoordinate T B (fieldPrime s T)
  let N := count z+succ (denominatorOf q)
  have bounds := TerminalDeterminantProduct.replicate z R q P h r N (factor s T)
    (baseLogDen s cutoffCoordinate T B) finite
  exact .andI nz (.andI bounds arch)

theorem replicated_width (P h r v : PTm 1)
    (fit : Γ ⊢[PRAAx] rankFraction a.movingInputs cutoffCoordinate (movingOrder t) r v) :
    Γ ⊢[PRAAx] le (repetitions a t B*P*h*v) (width a.movingInputs (movingOrder t) B (P*h*r)) :=
  width_covers (factor a.movingInputs (movingOrder t))
    (baseLogDen a.movingInputs cutoffCoordinate (movingOrder t) B) P h r v fit

#print axioms witness_of_bounds
#print axioms replicated_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
