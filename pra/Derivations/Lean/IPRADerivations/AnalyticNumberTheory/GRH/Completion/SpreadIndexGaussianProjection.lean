import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanGaussian
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularWitness

/-! # The regular projection from a Gaussian source

Use the two real coordinates of each source column throughout the
construction. The rank used in the orbit estimate is computed after
selecting the span and applying both regular projectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (sourceMetric)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalProjectedEnergy.Regular (gaussianBound)
open TerminalJoinNearBound (base)

def RegularProjection.gaussian (a : RegularProjection) (s : PTm 1) : RegularProjection :=
  { a with span := a.span.paired, H := sourceMetric s, width := s*two }

def RegularWitness.gaussian (w : RegularWitness) (s : PTm 1) : RegularWitness :=
  { w with projection := w.projection.gaussian s }

namespace RegularProjection

variable {Γ : List (Fm PTm 1)} (a : RegularProjection) (S : Inputs) (t : PTm 1) {W s : PTm 1}

theorem diagonal_of_gaussian (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (cols : Γ ⊢[PRAAx] a.span.reads (a.gaussian s).normalized W s)
    (bound : Γ ⊢[PRAAx] gaussianBound W a.span.N s (a.gaussian s).columns
      (base S cutoffCoordinate t) a.span.args) :
    Γ ⊢[PRAAx] (a.gaussian s).diagonal S t :=
  a.span.gaussian_orbit hq hp cols bound

#print axioms diagonal_of_gaussian

end RegularProjection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
