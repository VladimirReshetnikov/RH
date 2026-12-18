import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPrimaryRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScheduledAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardTail

/-! # A finite cutoff for the two primary inequalities

After the far cutoff the rounded source exponent is nonpositive.
Past the exceptional level the block charge vanishes as well.
The filling, the address tables and the reader bound the remaining
positive costs independently of the determinant being priced. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalMatrixValuation (optimalScale_nonpositive)
open RationalPrimeValuation (supportBound subst_supportBound)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack.BasisExponents (primaryHorizon primaryTests primary_outside)
open TerminalStandardTail (valid nonpositive)
open TerminalWeightedWitness (read)

variable {Γ : List (Fm PTm 2)}

theorem allowance_outside {n : ℕ} {Δ : List (Fm PTm n)} (I : Index n) (f s : PTm n)
    {p : PTm n} (big : Δ ⊢[PRAAx] le (succ I.level + I.cutoff) p) :
    Δ ⊢[PRAAx] allowance I p f s ≐ zero := by
  have ne := Order.ne_symm (Common.ne_of_lt (a := I.level) (le_trans (le_add_right _ _) big))
  have off := EffectiveIndexSupport.exceptional_zero_of_cutoff_le I.disc I.modulus I.steps
    (le_trans (le_add_left _ _) big)
  exact allowance_ordinary I f s ne
    (.impI (succ_ne_zero' _ (a := zero) (Prf.hyp0.eqSymm.eqTrans off.wk)))

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D J : PTm 1)

def horizon :=
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  primaryHorizon w.profile w.frame.cut + (supportBound J + (succ o.exceptionPrime + o.far))

theorem primary_after_horizon
    (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 1))
    (hp : Γ ⊢[PRAAx] prime (var 0))
    (big : Γ ⊢[PRAAx] le (Syn.shift (w.horizon S t D J)) (var 0)) :
    Γ ⊢[PRAAx] primaryTests w.profile w.frame.cut (w.selectedRank S t D) (var 0) (var 1)
      (w.basisAllowance S t D) (w.readerPrice J) (w.blockPrice S t D) := by
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  simp only [horizon, Syn.shift, PTm.subst_add, PTm.subst_succ, subst_supportBound] at big
  have rest := le_trans (le_add_left _ _) big
  have late : Γ ⊢[PRAAx] le (succ (Syn.shift o.exceptionPrime) + Syn.shift o.far) (var 0) :=
    le_trans (le_add_left _ _) rest
  have far : Γ ⊢[PRAAx] le (scalarAt o.far (var 1)) (var 0) := by
    rw [show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl, read]
    exact le_trans (le_add_left _ _) late
  have gain := nonpositive o (var 0) (var 1) ok far
  refine primary_outside _ _ _ _ hp ?_ ?_ ?_ ?_
  · rw [show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl, read]
    exact le_trans (le_add_right _ _) big
  · exact RationalPrimeValuationOrder.zle_neg gain
  · exact optimalScale_nonpositive _ _ hp (le_trans (le_add_right _ _) rest)
  · exact allowance_outside (sourceIndex o).shift _ _ late

#print axioms primary_after_horizon

end OrbitWitness
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
