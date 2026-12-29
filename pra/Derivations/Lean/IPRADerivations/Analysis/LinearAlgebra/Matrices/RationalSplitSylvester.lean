import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRadicalSolution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeSplitting

/-! # Sylvester equations between the two summands

After choosing coordinates on the summands, every algebra-linear
rectangle X admits an algebra-linear solution to WZ + X = ZT.
There are no nonzero algebra-linear intertwiners from T to W. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 24600

namespace LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (zeroMat matAdd)
open RationalMatrixAlgebra
open RationalPrimeSplitting (resolved summand deg coef subst_deg subst_coef)
open RationalStarAlgebraTraceForm (isRatAlg isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K B U C D W T X m r s h t : PTm n}

def rectangular (K B U C D X m r s h t : PTm n) :=
  let b := m*h
  let Y := embed B U X b (r*h) (s*h)
  compress C D (solution K (coef t) Y m h (deg t)) b (r*h) (s*h)

ipra_subst rectangular [subst_compress,subst_solution,subst_embed,subst_coef,subst_deg]

theorem embed_block (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a m r h B)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a s m h U)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a r s h X) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (embed B U X (m*h) (r*h) (s*h)) :=
  isBlockAlgMat_matMul alg (isBlockAlgMat_matMul alg hb hx) hu

theorem rectangular_solution (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (out : Γ ⊢[PRAAx] resolved E a K m h t)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a m r h B)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a s m h U)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a r m h C)
    (hd : Γ ⊢[PRAAx] isBlockAlgMat E a m s h D)
    (pb : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul (summand K m h t) B b b (r*h)) B b (r*h))
    (up : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul U (summand K m h t) (s*h) b b) (zeroMat (s*h) b) (s*h) b)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B (r*h) (m*h) (r*h)) (identityMat (r*h)) (r*h) (r*h))
    (ud : Γ ⊢[PRAAx] matEq (matMul U D (s*h) (m*h) (s*h)) (identityMat (s*h)) (s*h) (s*h))
    (ck : Γ ⊢[PRAAx] matEq (matMul C K (r*h) (m*h) (m*h)) (matMul W C (r*h) (r*h) (m*h)) (r*h) (m*h))
    (kd : Γ ⊢[PRAAx] matEq (matMul K D (m*h) (m*h) (s*h)) (matMul D T (m*h) (s*h) (s*h)) (m*h) (s*h))
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a r s h X) :
    let Z := rectangular K B U C D X m r s h t
    Γ ⊢[PRAAx] isBlockAlgMat E a r s h Z ⋏
      matEq (matAdd (matMul W Z (r*h) (r*h) (s*h)) X (r*h) (s*h))
        (matMul Z T (r*h) (s*h) (s*h)) (r*h) (s*h) := by
  have hy := embed_block alg.andE₁ hb hu hx
  have sol := solve alg out.andE₁ hk hy (embed_radical X pb up)
  exact .andI (isBlockAlgMat_matMul alg.andE₁ (isBlockAlgMat_matMul alg.andE₁ hc sol.andE₁) hd)
    (compress_sylvester ck kd cb ud sol.andE₂.andE₂)

theorem rectangular_kernel (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (out : Γ ⊢[PRAAx] resolved E a K m h t)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a m r h B)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a s m h U)
    (pb : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul (summand K m h t) B b b (r*h)) B b (r*h))
    (up : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul U (summand K m h t) (s*h) b b) (zeroMat (s*h) b) (s*h) b)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B (r*h) (m*h) (r*h)) (identityMat (r*h)) (r*h) (r*h))
    (ud : Γ ⊢[PRAAx] matEq (matMul U D (s*h) (m*h) (s*h)) (identityMat (s*h)) (s*h) (s*h))
    (kb : Γ ⊢[PRAAx] matEq (matMul K B (m*h) (m*h) (r*h)) (matMul B W (m*h) (r*h) (r*h)) (m*h) (r*h))
    (uk : Γ ⊢[PRAAx] matEq (matMul U K (s*h) (m*h) (m*h)) (matMul T U (s*h) (s*h) (m*h)) (s*h) (m*h))
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a r s h X)
    (wx : Γ ⊢[PRAAx] matEq (matMul W X (r*h) (r*h) (s*h)) (matMul X T (r*h) (s*h) (s*h)) (r*h) (s*h)) :
    Γ ⊢[PRAAx] matEq X (zeroMat (r*h) (s*h)) (r*h) (s*h) :=
  zero_of_embed cb ud (homogeneous alg out.andE₁ (embed_block alg.andE₁ hb hu hx)
    (embed_radical X pb up) (embed_commutes kb uk wx))

#print axioms embed_block
#print axioms rectangular_solution
#print axioms rectangular_kernel

end LeanProofs.IPRA.Analysis.RationalRadicalConjugacy
