import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameProductRows

/-! # Index of retained isotropic lists after projection

The projection removes columns killed by both product maps. If the
retained lists span after projection, the two original leading minors
control their rank and the two row indices enter multiplicatively. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalBorderedColumns (initial minorBlock read_minor initialIndex)
open RationalCommonIndex (frameIndex)
open RationalFrameIndex (separated_span)
open RationalImageIntersection (directSum directSum_integer)
open RationalIntegralBlocks (integerRect integer_zero integer_identity integer_vcat integer_neg
  integer_mul integer_add)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq matSub_zero_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B p h d j k U R l Z : PTm n}

namespace RationalFrameIndex

def removeColumns (P U R d m l : PTm n) :=
  matSub P (matMul U (matMul R P l d m) d l m) d m

theorem remove_integer {P m : PTm n} (ip : Γ ⊢[PRAAx] integerRect P d m)
    (iu : Γ ⊢[PRAAx] integerRect U d l) (ir : Γ ⊢[PRAAx] integerRect R l d) :
    Γ ⊢[PRAAx] integerRect (removeColumns P U R d m l) d m :=
  integer_add ip (integer_neg (integer_mul iu (integer_mul ir ip)))

theorem read_remove {D b : PTm n} (P R m : PTm n)
    (kill : Γ ⊢[PRAAx] matEq (matMul D U b d l) (zeroMat b l) b l) :
    Γ ⊢[PRAAx] matEq (matMul D (removeColumns P U R d m l) b d m) (matMul D P b d m) b m := by
  have zero := matEq_trans (matEq_symm (matMul_assoc D U (matMul R P l d m) b d l m))
    (matEq_trans (matMul_congr_left _ _ _ _ kill) (matMul_zero_left _ _ _ _))
  exact matEq_trans (matMul_sub_right _ _ _ b d m)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) zero) (matSub_zero_right _ _ _))

end RationalFrameIndex

namespace RationalMetricGraph.Coordinates

open RationalFrameIndex (removeColumns remove_integer read_remove)

def listSelection (j k : PTm n) := directSum (initial j k) (initial j k) (j+k) (j+k) j j

theorem retained_index (x y : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h (j+k) d) (back : Γ ⊢[PRAAx] y.frame B p h (j+k) d)
    (iu : Γ ⊢[PRAAx] integerRect U d l) (ir : Γ ⊢[PRAAx] integerRect R l d) :
    let r := j+k
    let b := r+h
    let A := y.products F N h r d
    let C := x.products B N h r d
    let L := signedLists F B d r
    let P := removeColumns L U R d (r+r) l
    let W := matMul P (listSelection j k) d (r+r) (j+j)
    (Γ ⊢[PRAAx] integerRect L d (r+r)) →
    (Γ ⊢[PRAAx] matEq (matMul (x.oppositeRows y N h r d) U (b+b) d l) (zeroMat (b+b) l) (b+b) l) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock A j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock C j k h) j)) →
    (Γ ⊢[PRAAx] matEq (matMul W Z d (j+j) (r+r)) P d (r+r)) →
    (Γ ⊢[PRAAx] rank W d (j+j) ≐ j+j ⋏ frameIndex W d (j+j) ≐
      frameIndex P d (r+r) * (initialIndex A j k h * initialIndex C j k h)) := by
  intro r b A C L P W il kill left right span
  have eq := matEq_trans (read_remove L R (r+r) kill) (x.read_lists y N front back)
  have ip := remove_integer il iu ir
  have ii : Γ ⊢[PRAAx] integerRect (initial j k) r j :=
    integer_vcat (integer_identity j) (integer_zero k j)
  exact separated_span ip (integer_mul ip (directSum_integer ii ii)) ii ii
    (read_minor left) (read_minor right) eq (matEq_refl _ _ _) span

#print axioms read_remove
#print axioms retained_index

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
