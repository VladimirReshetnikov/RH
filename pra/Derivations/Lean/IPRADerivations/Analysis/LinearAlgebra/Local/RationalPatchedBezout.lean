import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBezout
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # A Bézout relation for patched multipliers

For S′ = ZS + W and R′ = ZR + G, the two products S′W and R′ZP
sum to the identity after adding pF(Z + 2e − S) − TFP. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAlgebraQuotient (view)
open RationalBlockTriangular (matAdd matNeg)
open RationalIntegralBlocks (integerBasis integerRect integer_add integer_neg)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d T S R p Z W P F G : PTm n}

set_option maxHeartbeats 1800000 in
theorem patched_bezout_identity (S : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (rp : Γ ⊢[PRAAx] matEq Z (algMul E d R P) d one)
    (split : Γ ⊢[PRAAx] matEq (matAdd Z W d one) e d one)
    (zw : Γ ⊢[PRAAx] matEq (algMul E d Z W) (scaleMat (natCode p) F d one) d one)
    (gz : Γ ⊢[PRAAx] matEq (algMul E d G Z) (algMul E d T F) d one) :
    let S' := matAdd (algMul E d Z S) W d one
    let R' := matAdd (algMul E d Z R) G d one
    let H := algMul E d F (matSub (matAdd Z (matAdd e e d one) d one) S d one)
    let I := matNeg (algMul E d F P) d one
    let L := algMul E d Z P
    Γ ⊢[PRAAx] matEq (matAdd (matAdd (scaleMat (natCode p) H d one) (algMul E d T I) d one)
      (matAdd (algMul E d S' W) (algMul E d R' L) d one) d one) e d one := by
  dsimp only
  ipra_alg_expr comm with [rp,split,zw,gz]
  linear_combination (view comm S - view comm Z - 2) * zw + view comm P * gz -
    (view comm Z)^2 * rp + ((view comm Z)^2 + view comm Z + view comm W + 1) * split

theorem patched_bezout (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (is' : Γ ⊢[PRAAx] integerRect S d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iw : Γ ⊢[PRAAx] integerRect W d one) (ip : Γ ⊢[PRAAx] integerRect P d one)
    (if' : Γ ⊢[PRAAx] integerRect F d one)
    (rp : Γ ⊢[PRAAx] matEq Z (algMul E d R P) d one)
    (split : Γ ⊢[PRAAx] matEq (matAdd Z W d one) e d one)
    (zw : Γ ⊢[PRAAx] matEq (algMul E d Z W) (scaleMat (natCode p) F d one) d one)
    (gz : Γ ⊢[PRAAx] matEq (algMul E d G Z) (algMul E d T F) d one) :
    let S' := matAdd (algMul E d Z S) W d one
    let R' := matAdd (algMul E d Z R) G d one
    let H := algMul E d F (matSub (matAdd Z (matAdd e e d one) d one) S d one)
    let I := matNeg (algMul E d F P) d one
    Γ ⊢[PRAAx] bezoutFour E e d T S' R' p H I W (algMul E d Z P) := by
  have ih := integer_product base if' (integer_add (integer_add iz (integer_add ie ie))
    (integer_neg is'))
  exact .andI ih (.andI (integer_neg (integer_product base if' ip))
    (.andI iw (.andI (integer_product base iz ip) (patched_bezout_identity S comm rp split zw gz))))

#print axioms patched_bezout_identity
#print axioms patched_bezout

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
