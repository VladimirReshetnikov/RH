import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct

/-! # Combining two local choices along complementary residues

Write W = e − Z. The two choices (Z,C) and (B,W) have weighted
average (Y,V) with weights (Z,W). A second average ZY + WV differs
from the unit by exactly ZW(B+C−3e). This computes the error even
when the two weights are idempotent only modulo m. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
set_option maxHeartbeats 1800000
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalIntegralBlocks (integerBasis integerRect integer_add integer_neg)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y B C Z W M R : PTm n}

def blend (E d X Y Z W : PTm n) :=
  matAdd (algMul E d X Z) (algMul E d Y W) d one

def patchError (e d B C : PTm n) :=
  matSub (matAdd B C d one) (matAdd e (matAdd e e d one) d one) d one

ipra_subst blend [subst_matAdd,subst_algMul]
ipra_subst patchError [subst_matSub,subst_matAdd]

theorem integer_blend (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (iw : Γ ⊢[PRAAx] integerRect W d one) :
    Γ ⊢[PRAAx] integerRect (blend E d X Y Z W) d one :=
  integer_add (integer_product base ix iz) (integer_product base iy iw)

theorem integer_patchError (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ib : Γ ⊢[PRAAx] integerRect B d one) (ic : Γ ⊢[PRAAx] integerRect C d one) :
    Γ ⊢[PRAAx] integerRect (patchError e d B C) d one :=
  integer_add (integer_add ib ic) (integer_neg (integer_add ie (integer_add ie ie)))

theorem patch_identity (Z B C : PTm n) (c : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    let W := matSub e Z d one
    let Y := blend E d Z B Z W
    let V := blend E d C W Z W
    Γ ⊢[PRAAx] matEq (blend E d Y V Z W)
      (matAdd e (algMul E d (algMul E d Z W) (patchError e d B C)) d one) d one := by
  dsimp only [blend,patchError]
  ipra_alg_expr c

theorem patch_unit (B C : PTm n) (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] matEq (algMul E d Z (matSub e Z d one)) (scaleMat (natCode M) R d one) d one) :
    let W := matSub e Z d one
    let Y := blend E d Z B Z W
    let V := blend E d C W Z W
    Γ ⊢[PRAAx] matEq (blend E d Y V Z W)
      (matAdd e (scaleMat (natCode M) (algMul E d R (patchError e d B C)) d one) d one) d one := by
  have p := patch_identity Z B C c
  ipra_alg_expr c with [p,h]
  rw [p, h, _root_.mul_assoc]

#print axioms integer_blend
#print axioms integer_patchError
#print axioms patch_identity
#print axioms patch_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
