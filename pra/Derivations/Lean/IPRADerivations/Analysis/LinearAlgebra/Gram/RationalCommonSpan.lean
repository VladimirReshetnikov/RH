import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonDimension
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestedCut

/-! # The common columns span the joint kernel

First remove the last coordinates using independence of the
difference on the tail. Then remove the exceptional coordinates
using the nonsingular test minor. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (subMat vcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_hcat_vcat matMul_zero_right
  matAdd_zero_right matAdd_congr_matEq)
open RationalExceptionalImage (certificate selector)
open RationalIndependentColumns (kernel_head same_width right_of_equal_width independent_of_image tail_span)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_congr_matEq matSub_self)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V G b e m τ M f X R k : PTm n}

theorem test_inverse {A q : PTm n} (data : Γ ⊢[PRAAx] certificate A R e q) :
    let B := matMul (ratInv (RationalExceptionalImage.minor A R e q) q) (transpose (selector A e q) e q) q q e
    Γ ⊢[PRAAx] matEq (matMul B A q e q) (identityMat q) q q :=
  matEq_trans (matMul_assoc (ratInv (RationalExceptionalImage.minor A R e q) q) (transpose (selector A e q) e q) A q q e q)
    (matEq_trans (matMul_congr_right _ q q q data.andE₂.andE₂.andE₂)
      (ratInv_mul_left _ q data.andE₂.andE₂.andE₁))

theorem head_zero (x : Cut n) (h : Γ ⊢[PRAAx] x.agrees U V b) :
    Γ ⊢[PRAAx] matEq (matMul (matSub U V b b) (x.head b) b b x.width)
      (zeroMat b x.width) b x.width :=
  matEq_trans (matMul_sub_left U V _ b b x.width)
    (matEq_trans (matSub_congr_matEq h (matEq_refl _ _ _)) (matSub_self _ _ _))

theorem common_zero (x : Cut n) (h : Γ ⊢[PRAAx] x.agrees U V b) :
    Γ ⊢[PRAAx] matEq (matMul (matSub U V b b) x.common b b x.p) (zeroMat b x.p) b x.p := by
  let T := vcatMat (identityMat x.p) (zeroMat x.q x.p) x.p x.q x.p
  have pick : Γ ⊢[PRAAx] matEq (matMul (x.head b) T b x.width x.p) x.common b x.p :=
    matEq_trans (matMul_hcat_vcat x.common x.extra _ _ b x.p x.q x.p)
      (matEq_trans (matAdd_congr_matEq (matMul_id_right x.common b x.p)
        (matMul_zero_right b x.q x.p x.extra)) (matAdd_zero_right x.common b x.p))
  exact matEq_trans (matMul_congr_right _ b b x.p (matEq_symm pick))
    (matEq_trans (matEq_symm (matMul_assoc (matSub U V b b) (x.head b) T b b x.width x.p))
      (matEq_trans (matMul_congr_left T b x.width x.p (x.head_zero h)) (matMul_zero_left _ _ _ _)))

def commonCoords (x : Cut n) (X b m k : PTm n) :=
  subMat (subMat (matMul x.inverse X (x.width+m) b k) zero zero x.width k) zero zero x.p k

theorem span (x : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (h : Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q)
    (diff : Γ ⊢[PRAAx] matEq (matMul (matSub U V b b) X b b k) (zeroMat b k) b k)
    (kill : Γ ⊢[PRAAx] matEq (matMul G X e b k) (zeroMat e k) e k) :
    Γ ⊢[PRAAx] matEq (matMul x.common (x.commonCoords X b m k) b x.p k) X b k := by
  unfold prepared at data
  ipra_rcases data as ⟨size,_,rank,agree,zero,inv,_⟩
  have right := right_of_equal_width size inv
  have image := tail_span U V (x.head b) x.last x.inverse b b x.width m agree right
  have inj := independent_of_image P _ x.last _ b b m sp pp rank image
  have src := matEq_trans (matEq_symm (matMul_assoc (x.basis b m) x.inverse X b (x.width+m) b k))
    (matEq_trans (matMul_congr_left X b b k right) (matMul_id_left X b k))
  have hw := kernel_head (W := x.head b) (X := x.last) (p := x.width) (q := m)
    src (x.head_zero agree) diff inj
  exact kernel_head (W := x.common) (X := x.extra) (p := x.p) (q := x.q)
    hw zero kill (test_inverse h)

#print axioms span

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
