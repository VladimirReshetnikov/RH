import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldKernel

/-! # Test values on the projection onto the equalizer

The cut reads coordinates on the kernel of U − V. The tests vanish on
the common part, so only the extra coordinates contribute. Conversely,
the kernel projection fixes every extra column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalBlockMatrices (subMat vcatMat)
open RationalBlockRank (kernel_field projection projection_fixed)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_zero_left matMul_zero_right
  matAdd_congr_matEq matAdd_zero_left matAdd_comm)
open RationalIndependentColumns (kernel_head right_of_equal_width independent_of_image tail_span)
open RationalJacobiProduct (project)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V G b e m τ M f X r E a k h : PTm n}

def headCoords (x : Cut n) (X b m r : PTm n) :=
  subMat (matMul x.inverse X (x.width+m) b r) zero zero x.width r

def extraCoords (x : Cut n) (X b m r : PTm n) :=
  subMat (x.headCoords X b m r) x.p zero x.q r

theorem head_span (x : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (kill : Γ ⊢[PRAAx] matEq (matMul (matSub U V b b) X b b r) (zeroMat b r) b r) :
    Γ ⊢[PRAAx] matEq (matMul (x.head b) (x.headCoords X b m r) b x.width r) X b r := by
  unfold prepared at data
  ipra_rcases data as ⟨size,_,rank,agree,_,inv,_⟩
  have right := right_of_equal_width size inv
  have image := tail_span U V (x.head b) x.last x.inverse b b x.width m agree right
  have inj := independent_of_image P _ x.last _ b b m sp pp rank image
  have src := matEq_trans (matEq_symm (matMul_assoc (x.basis b m) x.inverse X b (x.width+m) b r))
    (matEq_trans (matMul_congr_left X b b r right) (matMul_id_left X b r))
  exact kernel_head (W := x.head b) (X := x.last) (p := x.width) (q := m)
    src (x.head_zero agree) kill inj

theorem extra_zero (x : Cut n) (agree : Γ ⊢[PRAAx] x.agrees U V b) :
    Γ ⊢[PRAAx] matEq (matMul (matSub U V b b) x.extra b b x.q) (zeroMat b x.q) b x.q := by
  let S := vcatMat (zeroMat x.p x.q) (identityMat x.q) x.p x.q x.q
  have pick : Γ ⊢[PRAAx] matEq (matMul (x.head b) S b x.width x.q) x.extra b x.q :=
    matEq_trans (matMul_hcat_vcat x.common x.extra _ _ b x.p x.q x.q)
      (matEq_trans (matAdd_congr_matEq (matMul_zero_right b x.p x.q x.common)
        (matMul_id_right x.extra b x.q)) (matAdd_zero_left x.extra b x.q))
  exact matEq_trans (matMul_congr_right _ b b x.q (matEq_symm pick))
    (matEq_trans (matEq_symm (matMul_assoc (matSub U V b b) (x.head b) S b b x.width x.q))
      (matEq_trans (matMul_congr_left S b x.width x.q (x.head_zero agree)) (matMul_zero_left _ _ _ _)))

theorem extra_span (x : Cut n)
    (head : Γ ⊢[PRAAx] matEq (matMul (x.head b) (x.headCoords X b m r) b x.width r) X b r)
    (kill : Γ ⊢[PRAAx] matEq (matMul G x.common e b x.p) (zeroMat e x.p) e x.p) :
    Γ ⊢[PRAAx] matEq (matMul G X e b r)
      (matMul (matMul G x.extra e b x.q) (x.extraCoords X b m r) e x.q r) e r := by
  let L := x.headCoords X b m r
  refine project G x.extra x.common X _ (x.commonCoords X b m r) e b r x.p x.q kill ?_
  refine matEq_trans (matEq_symm head) (matEq_trans
    (matMul_congr_right _ b x.width r (matEq_vcat_subMat L x.p x.q r)) ?_)
  exact matEq_trans (matMul_hcat_vcat x.common x.extra _ _ b x.p x.q r) (matAdd_comm _ _ b r)

theorem projected_values (x : Cut n)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V) :
    let b := k*h
    let Z := projection (matSub U V b b) k k h
    let Y := x.extraCoords Z b m b
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f) →
    (Γ ⊢[PRAAx] matEq (matMul G Z e b b) (matMul (matMul G x.extra e b x.q) Y e x.q b) e b ⋏
      matEq (matMul (matMul G Z e b b) x.extra e b x.q) (matMul G x.extra e b x.q) e x.q) := by
  intro b Z Y sp pp data
  have proj := kernel_field field (isBlockAlgMat_sub hu hv)
  have head := x.head_span sp pp data proj.andE₂
  have agree := data.andE₂.andE₂.andE₂.andE₁
  have kill := data.andE₂.andE₂.andE₂.andE₂.andE₁
  have fix := projection_fixed (x.extra_zero agree)
  exact .andI (x.extra_span head kill) (matEq_trans (matMul_assoc G Z x.extra e b b x.q)
    (matMul_congr_right G e b x.q fix))

#print axioms projected_values

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
