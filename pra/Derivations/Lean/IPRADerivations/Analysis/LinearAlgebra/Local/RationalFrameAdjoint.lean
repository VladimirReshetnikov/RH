import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameRetractions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic

/-! # An integral adjoint fixing both maps of a split frame

The columns B and D and their dual rows C and U determine inverse
Gram matrices. Conjugating transpose by the first Gram matrix fixes
every diagonal scaling in this frame, including the cleared inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e i A m b r B C D U : PTm n}

def frameGram (B D m b r : PTm n) :=
  matAdd (matMul B (transpose B m b) m b m) (matMul D (transpose D m r) m r m) m m

def frameDualGram (C U m b r : PTm n) :=
  matAdd (matMul (transpose C b m) C m b m) (matMul (transpose U r m) U m r m) m m

ipra_subst frameGram [subst_matAdd,subst_matMul,subst_transpose]
ipra_subst frameDualGram [subst_matAdd,subst_matMul,subst_transpose]

theorem frameGram_unimodular (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    Γ ⊢[PRAAx] unimodular p (frameGram B D m b r) (frameDualGram C U m b r) m := by
  unfold plane at x
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,cd,ub,part,_⟩ := x
  unfold unimodular frameGram frameDualGram
  refine ipra_and [?_,?_,?_,?_]
  · ipra_mat_integral
  · ipra_mat_integral
  · refine matEq_trans ?_ part
    ipra_mat_expr [transpose_congr_matEq cb,transpose_congr_matEq ud,
      transpose_congr_matEq cd,transpose_congr_matEq ub]
  refine matEq_trans ?_ (matEq_trans (transpose_congr_matEq part) (transpose_identityMat m))
  ipra_mat_expr [cb,ud,cd,ub]

theorem frameScale_adjoint (s : PTm n) (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let P := frameScale s B C D U m b r
    let J := frameGram B D m b r
    let H := frameDualGram C U m b r
    Γ ⊢[PRAAx] matEq P (matMul (matMul J (transpose P m m) m m m) H m m m) m m := by
  unfold plane at x
  ipra_obtain ⟨_,_,_,_,cb,ud,cd,ub,_⟩ := x
  dsimp only [frameScale,frameGram,frameDualGram]
  ipra_mat_expr [transpose_congr_matEq cb,transpose_congr_matEq ud,
    transpose_congr_matEq cd,transpose_congr_matEq ub]

theorem returnScale_adjoint (a : PTm n) (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let R := returnScale p a B C D U m b r
    let J := frameGram B D m b r
    let H := frameDualGram C U m b r
    Γ ⊢[PRAAx] matEq R (matMul (matMul J (transpose R m m) m m m) H m m m) m m := by
  dsimp only [returnScale,clearPower]
  ipra_mat_expr [matEq_symm (frameScale_adjoint (pInvPow p a) x)]

#print axioms frameGram_unimodular
#print axioms frameScale_adjoint
#print axioms returnScale_adjoint

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
