import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjustFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOutsideRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPricedConstants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramLiteral

/-! # Pay both local tests before computing the determinant multipliers

Scale the filling at the original prime deficits, then recompute
its size bound. The measurement reader and the choice of basis
are unchanged. In particular the multiplier is fixed before the
new observation mesh and the volume denominator are computed. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack.BasisExponents (adjusted adjusted_primary)
open TerminalIndexStack.ThetaCosts (atExceptions)
open TerminalReferenceGram (budget filling_bound)
open TerminalStandardTail (valid subst_valid)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def adjustedData :=
  let o := w.orbit
  let J := w.projection.span.reader
  adjusted o.profile o.frame.cut (o.selectedRank S t D)
    (o.basisAllowance S t D) (o.readerPrice J) (o.blockPrice S t D) (o.horizon S t D J)

def adjustedFrame : RegularWitness :=
  let a := w.adjustedData S t D
  let b := budget a.filling a.rows a.coordinates
  { w with frame := { w.frame with
      trace := { w.frame.trace with filling := a.filling }
      margin := { w.frame.margin with filling := b } } }

private theorem selected_filling (N : PTm 1)
    (h : Γ ⊢[PRAAx] TerminalGeneratorFilling.filling w.frame.trace.filling w.frame.trace.rows
      w.frame.trace.coordinates w.frame.margin.filling) :
    let e := ((w.computedConstants S t D N).selected S t D).frame
    Γ ⊢[PRAAx] TerminalGeneratorFilling.filling e.trace.filling e.trace.rows e.trace.coordinates
      e.margin.filling := by
  intro e
  simp only [e, selected, prepared, OrbitWitness.withBasis, OrbitWitness.profile,
    TerminalTraceGram.Data.withBasis, orbit, computedConstants, computedRatios, withRatios,
    OrbitWitness.withRatios, TerminalLatticeSample.ratioData]
  exact h

theorem adjusted_filling (N K : PTm 1) :
    let v := (w.adjustedFrame S t D).priced S t D N K
    let e := ((v.computedConstants S t D N).selected S t D).frame
    Γ ⊢[PRAAx] TerminalGeneratorFilling.filling e.trace.filling e.trace.rows e.trace.coordinates
      e.margin.filling := by
  intro v e
  apply v.selected_filling S t D N
  let a := w.adjustedData S t D
  exact filling_bound a.filling a.rows a.coordinates

variable {i k : PTm 1}
variable (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 0))
variable (hi : Γ ⊢[PRAAx] lt i w.frame.trace.rows)
variable (hk : Γ ⊢[PRAAx] lt k w.frame.trace.coordinates)
variable (hn : Γ ⊢[PRAAx] nonzero (cell w.frame.trace.filling i k))

private theorem at_of_all (N : PTm 1)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      TerminalIndexStack.BasisExponents.primaryTests w.orbit.profile w.orbit.frame.cut
        (w.orbit.selectedRank S t D) (var 0) (var 1) (w.orbit.basisAllowance S t D)
        (w.orbit.readerPrice w.projection.span.reader) (w.orbit.blockPrice S t D))) :
    Γ ⊢[PRAAx] w.orbit.primaryAt S t D w.projection.span.reader N := by
  unfold OrbitWitness.primaryAt OrbitWitness.atRatios atExceptions
  ipra_enter [small,hp,bad]
  exact h.allOpen.wk.wk.wk.impE hp

include ok hi hk hn

theorem all_adjusted :
    let o := w.orbit
    let J := w.projection.span.reader
    Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      TerminalIndexStack.BasisExponents.primaryTests (w.adjustedData S t D) o.frame.cut
        (o.selectedRank S t D) (var 0) (var 1) (o.basisAllowance S t D)
        (o.readerPrice J) (o.blockPrice S t D)) := by
  intro o J
  ipra_enter [hp] with [ok,hi,hk,hn] using [subst_valid,subst_nonzero,subst_cell]
  exact adjusted_primary o.profile o.frame.cut (o.selectedRank S t D)
    (o.basisAllowance S t D) (o.readerPrice J) (o.blockPrice S t D) (o.horizon S t D J)
    hp hi hk hn (.impI (o.primary_after_horizon S t D J ok.wk hp.wk .hyp0))

theorem adjusted_at (N K : PTm 1) :
    let v := (w.adjustedFrame S t D).priced S t D N K
    Γ ⊢[PRAAx] v.orbit.primaryAt S t D w.projection.span.reader N := by
  intro v
  have h := w.all_adjusted S t D ok hi hk hn
  apply v.at_of_all S t D N
  simp only [v, priced, exactMargins, quoted, adjustedFrame, orbit, OrbitWitness.profile,
    OrbitWitness.selectedRank, OrbitWitness.scheduledSteps, OrbitWitness.basisAllowance,
    OrbitWitness.readerPrice, OrbitWitness.blockPrice, adjustedData,
    TerminalIndexStack.BasisExponents.adjusted] at h ⊢
  exact h

#print axioms adjusted_filling
#print axioms all_adjusted
#print axioms adjusted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
