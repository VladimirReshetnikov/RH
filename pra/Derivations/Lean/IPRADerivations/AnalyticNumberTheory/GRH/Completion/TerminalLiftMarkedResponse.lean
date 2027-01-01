import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalClassPaths
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedBranch

/-! # The signed terminal restriction in observation coordinates

On a source vector with marked coordinates C the target coordinates are
the integral branch applied to C, scaled by the queried Gaussian scalar.
This works for a single observation column or the entire support table. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixColumn (column subst_column)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open SpreadCodedMatrixAlgebra (matScale matScale_congr rightMap_scale_right)
open SpreadMatrixTrace (same pre chain flip right_map_code)
open TerminalCoefficientColumn (observations filledResponse)
open TerminalLiftCredit (levelWidth)
open TerminalLiftPayload.Family (info read)
open TerminalReferenceGram (count selected selectedColumns)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

variable (I : PTm 1)

def branchCoordinates (e C K L : PTm 1) :=
  let N := count (pairedSource s x t) (slots s x t)
  matScale (branchScalar s x t I e) (rightMap (integralBranch s x t) C K N L) K L

variable (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)

include srcF srcG large in
theorem marked_input (e Z C L : PTm 1)
    (input : Γ ⊢[PRAAx] sourceCoordinates s x t Z C L) :
    let d := slots s x t
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let K := count (pairedTarget s x t) d
    let Y := selectedColumns (pairedTarget s x t) d
    Γ ⊢[PRAAx] rightMap Y (branchCoordinates s x t I e C K L) k K L ≐
      rightMap (restriction s x t I e) Z k m L := by
  intro d m k K Y
  refine Prf.eqSymm (right_map_code ?_)
  exact chain (restriction_columns s x t I e Z L srcF srcG large)
    (chain (matScale_congr (.eqRefl _) (integralBranch_action s x t input))
      (flip (rightMap_scale_right _ _ _ _ _ _)))

variable (ε : PTm 2) (d : Data 1) (A T U i j h : PTm 1)
    (rows : Γ ⊢[PRAAx] d.rows ≐ targetWidth s x t)
    (coords : Γ ⊢[PRAAx] d.coordinates ≐ count (pairedTarget s x t) (slots s x t))
    (fill : Γ ⊢[PRAAx] d.filling ≐ selected (pairedTarget s x t) (slots s x t))

include srcF srcG large rows coords fill

theorem marked_read (Z C L : PTm 1)
    (input : Γ ⊢[PRAAx] sourceCoordinates s x t Z C L) :
    let w := info d A T (var 0)
    let e := read ε i j h U w
    let m := levelWidth s x t (nearRank x)
    let Y := matrix d.filling d.rows d.coordinates
    Γ ⊢[PRAAx] rightMap Y (branchCoordinates s x t I e C d.coordinates L) d.rows d.coordinates L ≐
      rightMap (read (signedProjection s x t I ε) i j h U w) Z d.rows m L := by
  dsimp only [branchCoordinates]
  have act := marked_input s x t I srcF srcG large (read ε i j h U (info d A T (var 0))) Z C L input
  dsimp only [selectedColumns] at act
  ipra_rw [paired_target_count s x t] at act using [subst_matrix,subst_rightMap]
  ipra_rw [signed_read_at s x t I ε d A T U i j h,rows,coords,fill] using
    [subst_rightMap,subst_matrix,SpreadCodedMatrixAlgebra.subst_matScale]
  exact act

theorem marked_response (V Z C : PTm 1)
    (input : Γ ⊢[PRAAx] sourceCoordinates s x t Z C d.support)
    (output : let e := read ε i j h U (info d A T (var 0))
      Γ ⊢[PRAAx] same (observations V d.degree i d.coordinates d.support)
        (branchCoordinates s x t I e C d.coordinates d.support) d.coordinates d.support) :
    let w := info d A T (var 0)
    let m := levelWidth s x t (nearRank x)
    Γ ⊢[PRAAx] filledResponse (matrix d.filling d.rows d.coordinates) V d.degree i
      d.rows d.coordinates d.support ≐
      rightMap (read (signedProjection s x t I ε) i j h U w) Z d.rows m d.support := by
  refine Prf.eqTrans ?_ (marked_read s x t I srcF srcG large ε d A T U i j h rows coords fill
    Z C d.support input)
  exact right_map_code (pre (matrix d.filling d.rows d.coordinates) d.rows output)

theorem marked_response_column (V Z C a : PTm 1)
    (ha : Γ ⊢[PRAAx] lt a d.support)
    (input : Γ ⊢[PRAAx] sourceCoordinates s x t Z C one)
    (output : let e := read ε i j h U (info d A T (var 0))
      Γ ⊢[PRAAx] column (observations V d.degree i d.coordinates d.support) a
        (branchCoordinates s x t I e C d.coordinates one) d.coordinates) :
    let w := info d A T (var 0)
    let m := levelWidth s x t (nearRank x)
    let F := filledResponse (matrix d.filling d.rows d.coordinates) V d.degree i
      d.rows d.coordinates d.support
    Γ ⊢[PRAAx] column F a (rightMap (read (signedProjection s x t I ε) i j h U w) Z d.rows m one)
      d.rows := by
  dsimp only
  have act := marked_read s x t I srcF srcG large ε d A T U i j h rows coords fill Z C one input
  ipra_rw [← act] using [subst_column]
  exact GaussianMatrixColumn.product (matrix d.filling d.rows d.coordinates) d.rows ha output

#print axioms marked_input
#print axioms marked_read
#print axioms marked_response
#print axioms marked_response_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
