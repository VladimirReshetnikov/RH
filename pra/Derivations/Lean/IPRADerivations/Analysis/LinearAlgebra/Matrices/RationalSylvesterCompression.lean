import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRadicalConjugacy

/-! # Compressing a commutator to a rectangular Sylvester equation

The map X ↦ B X U embeds rectangular matrices into the radical of
a projector. The retractions C B = I and U D = I recover X. With
compatible actions, a solution on the full space compresses to a
solution on the rectangle, and homogeneous solutions lift back. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

open_ipra
open RationalBlockTriangular (zeroMat matAdd matMul_zero_pair_right)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P K W T B U C D X Z b r s : PTm n}

def embed (B U X b r s : PTm n) := matMul (matMul B X b r s) U b s b
def compress (C D Z b r s : PTm n) := matMul (matMul C Z r b b) D r b s

ipra_subst embed [subst_matMul]
ipra_subst compress [subst_matMul]

theorem embed_radical (X : PTm n)
    (pb : Γ ⊢[PRAAx] matEq (matMul P B b b r) B b r)
    (up : Γ ⊢[PRAAx] matEq (matMul U P s b b) (zeroMat s b) s b) :
    Γ ⊢[PRAAx] inRadical P (embed B U X b r s) b := by
  refine .andI ?_ (matMul_zero_pair_right (matMul B X b r s) b up)
  unfold embed
  ipra_mat_mul [pb]

theorem compress_embed (X : PTm n)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B r b r) (identityMat r) r r)
    (ud : Γ ⊢[PRAAx] matEq (matMul U D s b s) (identityMat s) s s) :
    Γ ⊢[PRAAx] matEq (compress C D (embed B U X b r s) b r s) X r s := by
  unfold compress embed
  ipra_mat_mul [cb,ud]

theorem zero_of_embed
    (cb : Γ ⊢[PRAAx] matEq (matMul C B r b r) (identityMat r) r r)
    (ud : Γ ⊢[PRAAx] matEq (matMul U D s b s) (identityMat s) s s)
    (h : Γ ⊢[PRAAx] matEq (embed B U X b r s) (zeroMat b b) b b) :
    Γ ⊢[PRAAx] matEq X (zeroMat r s) r s := by
  refine matEq_trans (matEq_symm (compress_embed X cb ud)) ?_
  unfold compress
  ipra_mat_expr [h]

theorem embed_commutes
    (kb : Γ ⊢[PRAAx] matEq (matMul K B b b r) (matMul B W b r r) b r)
    (uk : Γ ⊢[PRAAx] matEq (matMul U K s b b) (matMul T U s s b) s b)
    (wx : Γ ⊢[PRAAx] matEq (matMul W X r r s) (matMul X T r s s) r s) :
    Γ ⊢[PRAAx] commutes K (embed B U X b r s) b := by
  unfold commutes embed
  ipra_mat_mul [kb,wx,matEq_symm uk]

theorem compress_sylvester
    (ck : Γ ⊢[PRAAx] matEq (matMul C K r b b) (matMul W C r r b) r b)
    (kd : Γ ⊢[PRAAx] matEq (matMul K D b b s) (matMul D T b s s) b s)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B r b r) (identityMat r) r r)
    (ud : Γ ⊢[PRAAx] matEq (matMul U D s b s) (identityMat s) s s)
    (eq : Γ ⊢[PRAAx] matEq (matAdd (matMul K Z b b b) (embed B U X b r s) b b)
      (matMul Z K b b b) b b) :
    let A := compress C D Z b r s
    Γ ⊢[PRAAx] matEq (matAdd (matMul W A r r s) X r s) (matMul A T r s s) r s := by
  intro A
  have h := matMul_congr_left D r b s (matMul_congr_right C r b b eq)
  refine matEq_trans ?_ (matEq_trans h ?_)
  · unfold A compress embed
    ipra_mat_expr [ck,cb,ud]
  · unfold A compress
    ipra_mat_mul [kd]

#print axioms embed_radical
#print axioms compress_embed
#print axioms zero_of_embed
#print axioms embed_commutes
#print axioms compress_sylvester

end LeanProofs.IPRA.Analysis.RationalRadicalConjugacy
