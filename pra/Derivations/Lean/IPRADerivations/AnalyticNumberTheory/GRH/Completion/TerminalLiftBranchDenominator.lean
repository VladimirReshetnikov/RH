import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchFlag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchTrimDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchTrimDrop
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchTrimExpense

/-! # An integral projected seed within the terminal expense

Compute the multiplier on the diagram left after deleting the
initial rank minus one rows. Restore those rows to obtain integral
entries at the actual target width, at the same cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (groups tag tag_covers assigned)
open GaussianFillingBranch (branchSeed trim trimMultiplier trim_denominator)
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianNaturalMultiples (signed_natural)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSignedInteger (natCode normalize_one)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open TerminalDiagramRadix (diagramDegree)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (blockWidth edgeRank)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def branchDenominator :=
  let M := fullCount s.leftModulus x
  let R := pred (edgeRank s x t (nearRank x))
  trimMultiplier tag (targetDiagram s x t) (groups M R) (slots s x t) M (blockWidth s x t)
    (pred (data s x t one zero).rank)

def seedVector :=
  branchSeed (targetDiagram s x t) (lastDiagram s x t) (slots s x t)

def projectedSeed :=
  let k := targetWidth s x t
  rightMap (targetProjection s x t) (seedVector s x t) k k one

def clearedSeed :=
  matScale (embed (natCode (branchDenominator s x t))) (projectedSeed s x t)
    (targetWidth s x t) one

theorem branch_denominator (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let d := slots s x t
    let T := diagramDegree (trim (targetDiagram s x t) d (pred (data s x t one zero).rank)) d
    let a := branchDenominator s x t
    Γ ⊢[PRAAx] le one a ⋏ le a (pw (pw T T) (num 3)) ⋏
      integerRect (clearedSeed s x t) (targetWidth s x t) one := by
  intro d T a
  have base := trim_denominator (target_valid s x t) (target_branches s x t srcF srcG large)
    (target_room s x t srcF srcG large) (target_initial_columns s x t) (tag_covers _ _)
    (assigned lowerProgram _ _ _ _ _) (target_dimensions_at_least s x t)
    (target_spare_row s x t large) (short_drop s x t srcF srcG large)
  refine .andI base.andE₁ (.andI base.andE₂.andE₁ ?_)
  have e : Γ ⊢[PRAAx] embed (natCode a) ≐ naturalPoint a :=
    (embed_congr (normalize_one (ZT.ofNat a))).eqTrans (signed_natural a)
  dsimp only [clearedSeed,projectedSeed]
  ipra_rw [e,target_projection s x t] using [subst_integerRect,subst_matScale,subst_rightMap]
  exact base.andE₂.andE₂

theorem denominator_expense (B : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    let a := branchDenominator s x t
    Γ ⊢[PRAAx] le (a*a) (expense s x t B) := by
  have cut := le_trans (le_add_right (cutoffWithPlaces s t) _) large
  exact trim_expense s x t B srcF srcG six large hB (trim_degree s x t srcF srcG cut)
    (branch_denominator s x t srcF srcG cut).andE₂.andE₁

#print axioms branch_denominator
#print axioms denominator_expense

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
