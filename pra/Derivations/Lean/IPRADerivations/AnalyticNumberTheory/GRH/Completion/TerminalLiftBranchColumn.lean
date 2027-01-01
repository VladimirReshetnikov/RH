import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchGroup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchExactGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchFlag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchRoom

/-! # Evaluating the last restriction on flag vectors

Project one seed and scale it by the hook multiplier and the signed
Gaussian factor. Every evaluation reduces to applying the smaller
matrix action to this fixed vector, after clearing the pivots. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (operator vector)
open GaussianFillingBlocks (tag_covers assigned)
open GaussianFillingBranch (branchSeed branchSeed_gram transformed clearingProduct multiplierProduct
  projected_branch subst_embedding)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGaussianEmbedding (embed)
open RationalSignedInteger (natCode)
open SpreadCodedMatrixAlgebra (matId matScale subst_matScale matScale_congr scale_columns)
open SpreadMatrixTrace (same subst_same chain assoc)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram)
open TerminalLiftCredit (levelWidth incoming_valid)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def seedVector :=
  branchSeed (targetDiagram s x t) (lastDiagram s x t) (slots s x t)

def projectedSeed :=
  let k := targetWidth s x t
  rightMap (targetProjection s x t) (seedVector s x t) k k one

def signedSeed (I ε : PTm 1) :=
  let k := targetWidth s x t
  matScale (branchScalar s x t I ε)
    (matScale (embed (natCode (branchHook s x))) (projectedSeed s x t) k one) k one

theorem seed_unit (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] gram (seedVector s x t) (targetWidth s x t) one ≐ matId one :=
  branchSeed_gram (target_valid s x t) (target_branches s x t srcF srcG large)
    (target_room s x t srcF srcG large)

theorem projected_column (W : PTm 1) (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let A := targetDiagram s x t
    let D := lastDiagram s x t
    let d := slots s x t
    let X := repeatAtPlaces s x t W
    let U := operator A (transformed A X d) d
    let B := adjoint (branchMap s x t (chosenMask s x t)) m k
    let T := rightMap (targetProjection s x t) B k k m
    Γ ⊢[PRAAx] same
      (matScale (clearingProduct A D X d) (rightMap T (vector D X d) k m one) k one)
      (matScale (multiplierProduct A D X d) (rightMap U (projectedSeed s x t) k k one) k one)
      k one := by
  intro m k A D d X U B T
  refine chain (matScale_congr (.eqRefl _) (assoc (targetProjection s x t) B (vector D X d)
    k k m one)) ?_
  unfold B branchMap
  dsimp only [projectedSeed]
  ipra_rw [chosen_diagram s x t srcF srcG large,target_projection s x t] using
    [subst_same,subst_matScale,subst_rightMap,subst_adjoint,subst_embedding]
  exact projected_branch W (target_valid s x t) (incoming_valid s x t (nearRank x))
    (target_branches s x t srcF srcG large) (target_room s x t srcF srcG large)
    (last_initial_columns s x t) (tag_covers _ _) (assigned lowerProgram _ _ _ _ _)

theorem restriction_column (I ε W : PTm 1) (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let A := targetDiagram s x t
    let D := lastDiagram s x t
    let d := slots s x t
    let X := repeatAtPlaces s x t W
    let U := operator A (transformed A X d) d
    let T := restriction s x t I ε
    Γ ⊢[PRAAx] same
      (matScale (clearingProduct A D X d) (rightMap T (vector D X d) k m one) k one)
      (matScale (multiplierProduct A D X d) (rightMap U (signedSeed s x t I ε) k k one) k one)
      k one :=
  scale_columns (branchScalar s x t I ε) (scale_columns (embed (natCode (branchHook s x)))
    (projected_column s x t W srcF srcG large))

#print axioms seed_unit
#print axioms projected_column
#print axioms restriction_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
