import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedBranch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchCoefficients

/-! # The terminal restriction in supplied marked bases

An integer matrix acts on the source coordinates. Expansion in the
target basis and multiplication by the observation scalar recover
the signed restriction. The two certificates have separate roles. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (labelled_count markedColumns markedMap markedMap_integer)
open GaussianFillingBlocks (groups tag)
open GaussianFillingBranch (restriction_marked_exact)
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadCodedMatrixAlgebra (matScale matScale_congr)
open SpreadMatrixTrace (same chain flip)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)
open TerminalLiftCredit (levelWidth)
open TerminalRateDiagramRows (edgeRank)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1) {P Q K N U Z V T : PTm 1}

def integralBranch (Q K N Z : PTm 1) :=
  let d := slots s x t
  markedMap (unsignedRestriction s x t) (targetLabels s x t) d Q K (sourceLabels s x t) d N Z

theorem target_count :
    Γ ⊢[PRAAx] retainedFillingCount (targetLabels s x t) (slots s x t) ≐ targetWidth s x t :=
  labelled_count tag _ _ _ _ _

theorem integralBranch_integer (Q K : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (src : let L := sourceLabels s x t
      let d := slots s x t
      Γ ⊢[PRAAx] diagramCertificateBit L P (diagramRadix L d) d N U Z ≐ one) :
    Γ ⊢[PRAAx] integerRect (integralBranch s x t Q K N Z) K N := by
  refine markedMap_integer _ _ _ _ src ?_
  ipra_rw [target_count s x t,source_count s x t] using [subst_integerRect,subst_rightMap]
  exact source_integral s x t srcF srcG large

theorem integralBranch_exact (I ε N Z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] markedRowsValid (targetLabels s x t) Q (slots s x t) K)
    (tgt : let J := targetLabels s x t
      let d := slots s x t
      Γ ⊢[PRAAx] diagramCertificateBit J Q (diagramRadix J d) d K V T ≐ one) :
    let d := slots s x t
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let B := integralBranch s x t Q K N Z
    let X := markedColumns (sourceLabels s x t) d N Z
    let Y := markedColumns (targetLabels s x t) d K T
    Γ ⊢[PRAAx] same (rightMap (restriction s x t I ε) X k m N)
      (matScale (branchScalar s x t I ε) (rightMap Y B k K N) k N) k N := by
  let M := fullCount s.leftModulus x
  let F := groups M (edgeRank s x t (nearRank x))
  have recon := restriction_marked_exact (lastDiagram s x t) F M (branchDenominator s x t)
    Z N (target_valid s x t) hq tgt
  exact chain (restriction_columns s x t I ε _ N srcF srcG large)
    (matScale_congr (.eqRefl _) (flip recon))

#print axioms target_count
#print axioms integralBranch_integer
#print axioms integralBranch_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
