import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSignedRadii
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramLiteral

/-! # Computing the two scalar prices and the filling bound

Both changes can be arbitrary nonzero rationals. Compute the two
signed logarithmic prices, set the intermediate margins to the
absolute values, and take the actual cap of the filling.
The graph test clears all places with those same multipliers, so
there are no additional finite correction rows. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalPolynomialDiagonal (amount_nonzero)
open RationalPrimeValuation (nonzero prescribed_nonzero)
open TerminalIndexStack.BasisExponents (uniformAmount gamma_nonzero)
open TerminalLatticeSample (compile constantLabels
  signedRadii signedQuote estimates_of_signed matrixEstimates estimates)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open TerminalReferenceGram (budget)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K : PTm 1)

def uniformVolumeAmount :=
  let o := w.orbit
  let J := w.projection.span.reader
  uniformAmount o.profile o.frame.cut (o.selectedRank S t D) (o.basisAllowance S t D)
    (o.readerPrice J) (o.horizon S t D J)

def uniformQuote : RegularWitness :=
  let g := w.gammaAmount S t D
  let v := w.uniformVolumeAmount S t D
  let a := w.frame.trace
  let b := { w.frame.margin with filling := budget a.filling a.rows a.coordinates }
  { w with frame := { w.frame with
      arch := signedQuote w.frame.arch g v (denominator S cutoffCoordinate t w.M) K
      margin := signedRadii b g v
      gamma := zero, volume := zero } }

theorem uniform_labels :
    let a := (w.uniformRatios S t D).selected S t D
    let e := a.frame
    let d := compile e.trace e.cut (a.selectedRank S t D) e.u
    Γ ⊢[PRAAx] constantLabels d.gamma e.trace.degree (w.gammaAmount S t D) ⋏
      constantLabels d.volume e.trace.degree (w.uniformVolumeAmount S t D) :=
  w.constant_pair_labels S t D (w.gammaAmount S t D) (w.uniformVolumeAmount S t D)

theorem uniform_estimates (hm : Γ ⊢[PRAAx] le one w.orbit.profile.degree)
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M)) :
    let v := w.uniformQuote S t D K
    let a := (v.uniformRatios S t D).selected S t D
    let e := a.frame
    let k := a.selectedRank S t D
    let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
    (Γ ⊢[PRAAx] matrixEstimates e.trace e.cut k rate e.margin e.u) →
      (Γ ⊢[PRAAx] estimates e.trace e.cut k rate e.margin e.u) := by
  intro v a e k rate mat
  let f := w.frame.trace
  let b := { w.frame.margin with filling := budget f.filling f.rows f.coordinates }
  have hg : Γ ⊢[PRAAx] nonzero (v.gammaAmount S t D) :=
    gamma_nonzero v.orbit.profile v.orbit.frame.cut (v.orbit.selectedRank S t D)
  have hv : Γ ⊢[PRAAx] nonzero (v.uniformVolumeAmount S t D) :=
    amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _)
  exact estimates_of_signed e.trace e.cut k w.frame.arch b e.u _ _ _ K hm
    (v.uniform_labels S t D) hg hv hd mat

#print axioms uniform_labels
#print axioms uniform_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
