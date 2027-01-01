import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoefficientSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianProjectionScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchHook
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchMask

/-! # Compress the last adjoint to the flag coefficient span

Use one matrix of independent labels at each place and share it
among that place's columns. The table of coefficients determines
the output projection. A natural multiplier with the given cost is
enough for the estimate. Whether it clears the denominators on
the integral source lattice is a separate question. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianEuclideanDistanceName (fraction)
open GaussianFillingAction (labelled flagDegree flagTable labelled_table_shape)
open GaussianFillingBlocks (groups tag)
open GaussianMatrixEnergy (squaredGain squaredGain_projected_adjoint_exact)
open GaussianRationalMetric (qnormSq)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGaussianEmbedding (embed)
open RationalLogarithmRate (under top bottom)
open RationalSignedInteger (natCode)
open SpreadCodedMatrixAlgebra (matId subst_matId matScale)
open SpreadOrthogonalProjector (adjoint gram subst_gram)
open SpreadProjectorSize (onto)
open TerminalLiftCredit (levelWidth)
open TerminalRateDiagramRows (edgeRank blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def targetLabels :=
  let M := fullCount s.leftModulus x
  let R := pred (edgeRank s x t (nearRank x))
  labelled tag (targetDiagram s x t) (groups M R) (slots s x t) M (blockWidth s x t)

def generators := flagTable (targetLabels s x t) (slots s x t)
def generatorCount := succ (flagDegree (targetLabels s x t) (slots s x t))

def compression (c z : PTm 1) :=
  let m := levelWidth s x t (nearRank x)
  let k := targetWidth s x t
  let P := onto (generators s x t) k (generatorCount s x t)
  let U := branchMap s x t (chosenMask s x t)
  matScale z (matScale (embed (natCode c)) (rightMap P (adjoint U m k) k k m) k m) k m

theorem generators_shape :
    Γ ⊢[PRAAx] shape (generators s x t) (targetWidth s x t) (generatorCount s x t) :=
  labelled_table_shape _ _ _ _ _ _

theorem target_gram (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] gram (branchMap s x t (chosenMask s x t)) (levelWidth s x t (nearRank x))
      (targetWidth s x t) ≐ matId (targetWidth s x t) := by
  ipra_rw [chosen_width s x t srcF srcG large] using [subst_gram,subst_matId]
  exact branch_gram s x t (chosenMask s x t)

theorem compression_gain {J C Y c z : PTm 1} {b : ZT 1}
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] le one J) (price : Γ ⊢[PRAAx] under C Y J b)
    (hc : Γ ⊢[PRAAx] le (c*c) C) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one Y) :
    Γ ⊢[PRAAx] squaredGain (compression s x t c z) (targetWidth s x t)
      (levelWidth s x t (nearRank x)) (fraction (top J b) (bottom J b)) :=
  squaredGain_projected_adjoint_exact hj price (generators_shape s x t)
    (target_gram s x t srcF srcG large) hc hz

#print axioms generators_shape
#print axioms target_gram
#print axioms compression_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
