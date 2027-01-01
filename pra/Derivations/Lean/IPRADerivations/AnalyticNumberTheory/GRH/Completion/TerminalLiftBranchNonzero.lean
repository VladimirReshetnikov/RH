import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchTop
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchSource

/-! # A nonzero integral map on the selected terminal coordinates

Use the upper witness at every place. Its restricted image has top
coordinate equal to the positive clearing denominator. Reconstructing
this image from the selected coordinates rules out the zero matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianCoordinateTransport (nonzero_of_entry)
open GaussianFillingAction (seedIndex seedIndex_spec)
open GaussianFillingBlocks (tag_covers assigned groups)
open GaussianFillingBranch (room_fits witnessInputs restriction_witness)
open GaussianKroneckerOperations (matZero)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_ne_zero)
open GaussianRationalRightMapRank (rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadMatrixTrace (same)
open TerminalLiftCredit (levelWidth incoming_valid)
open TerminalRateDiagramRows (edgeRank rowProgram)
open TerminalReferenceGram (count)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def branchWitness :=
  let M := fullCount s.leftModulus x
  witnessInputs (groups M (edgeRank s x t (nearRank x))) M

variable (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)

include srcF srcG large

theorem unsigned_top :
    let m := levelWidth s x t (nearRank x)
    let V := sourceVector s x t (branchWitness s x t)
    let i := seedIndex (targetDiagram s x t) (slots s x t)
    Γ ⊢[PRAAx] cell (rightMap (unsignedRestriction s x t) V (targetWidth s x t) m one) i zero ≐
      naturalPoint (branchDenominator s x t) :=
  restriction_witness _ (target_valid s x t) (incoming_valid s x t (nearRank x))
    (target_branches s x t srcF srcG large) (target_room s x t srcF srcG large) (tag_covers _ _)
    (assigned lowerProgram _ _ _ _ _) (assigned rowProgram _ _ _ _ _)
    (target_initial_columns s x t) (last_initial_columns s x t)

theorem integralBranch_nonzero :
    let d := slots s x t
    let N := count (pairedSource s x t) d
    let K := count (pairedTarget s x t) d
    Γ ⊢[PRAAx] neg (same (integralBranch s x t) (matZero K N) K N) := by
  have fit := room_fits (target_branches s x t srcF srcG large) (target_room s x t srcF srcG large)
  have hi := (seedIndex_spec (target_valid s x t) fit).andE₁
  have input := readSource_vector (Γ := Γ) s x t (branchWitness s x t)
  have top := unsigned_top s x t srcF srcG large
  have nz := natural_point_ne_zero (branch_denominator s x t srcF srcG large).andE₁
  exact nonzero_of_entry (integralBranch_action s x t input) hi (le_refl one)
    (.impI (nz.wk.impE (top.eqSymm.wk.eqTrans Prf.hyp0)))

#print axioms unsigned_top
#print axioms integralBranch_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
