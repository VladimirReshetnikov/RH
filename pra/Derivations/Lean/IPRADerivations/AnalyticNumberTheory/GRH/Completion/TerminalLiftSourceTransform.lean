import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapCode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSampleCoordinates

/-! # A single integer matrix from the source sum to the unsigned response

Compose the extraction of marked coordinates with the integral branch.
The matrix depends only on the two diagrams and on the marking searches.
The source sum may be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (splitting_integer)
open GaussianIntegerCells (integerRect integerRect_rightMap)
open GaussianRationalRightMapRank (rightMap)
open GaussianRightMapCode (right_map_compose)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalFillingDiagramGrid (identityMatrix)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearch)
open TerminalReferenceGram (count)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def sourceRows := retainedFillingCount (pairedSource s x t) (slots s x t)

def sourceTransform (K : PTm 1) :=
  let S := pairedSource s x t
  let d := slots s x t
  let r := count S d
  let E := identityMatrix S (fstT (diagramMarkingSearch S d)) d r
  rightMap (integralBranch s x t) E K r (sourceRows s x t)

theorem sourceTransform_integer
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let K := count (pairedTarget s x t) (slots s x t)
    Γ ⊢[PRAAx] integerRect (sourceTransform s x t K) K (sourceRows s x t) :=
  integerRect_rightMap (integralBranch_integer s x t srcF srcG large) (splitting_integer _ _ _ _ _ _)

theorem sourceTransform_apply (Z K : PTm 1) :
    Γ ⊢[PRAAx] rightMap (sourceTransform s x t K) Z K (sourceRows s x t) one ≐
      unsignedCoordinates s x t (readSource s x t Z one) K :=
  right_map_compose _ _ _ _ _ _ _

#print axioms sourceTransform_integer
#print axioms sourceTransform_apply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
