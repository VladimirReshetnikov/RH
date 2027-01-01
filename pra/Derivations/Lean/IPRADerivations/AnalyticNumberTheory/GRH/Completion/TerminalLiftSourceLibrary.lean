import IPRADerivations.Analysis.Polynomials.Horner.RationalMatrixLibrary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSourceTransform

/-! # From approximations of the source sums to unsigned coordinates

One address in the original library supplies all the coordinates.
Their new addresses occupy a single consecutive interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open GaussianIntegerCells (integerRect)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalConstantEvaluation (evaluated matrixLibrary library_close)
open TerminalGeneratorReadback (value)
open TerminalLiftResidual (close productPrecision)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t K : PTm 1)

def sourceLibrary (H m : PTm 1) :=
  matrixLibrary (sourceTransform s x t K) K (sourceRows s x t) H m

def sourcePrecision (D : PTm 1) :=
  productPrecision (sourceTransform s x t K) K (sourceRows s x t) D

theorem source_library_close (H m z Z i l D : PTm 1)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] integerRect (sourceTransform s x t K) K (sourceRows s x t))
    (hi : Γ ⊢[PRAAx] lt i (length H)) (hl : Γ ⊢[PRAAx] lt l K)
    (h : Γ ⊢[PRAAx] close (evaluated (entry H i) (sourceRows s x t) m z) Z
      (sourceRows s x t) zero zero one (sourcePrecision s x t K D)) :
    Γ ⊢[PRAAx] distanceBounded (value (entry (sourceLibrary s x t K H m) (i*K+l)) m z)
      (cell (unsignedCoordinates s x t (readSource s x t Z one) K) l zero) one D := by
  ipra_rw [← sourceTransform_apply s x t Z K] using [subst_cell]
  exact library_close z Z hm hd hA hi hl h

#print axioms source_library_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
