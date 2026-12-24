import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPatchedBezout
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientInterchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry

/-! # A kernel partner from a split of the unit

Start with TS = pR. Write Z = RP and W = e − Z with ZW = pF
and TW = pG. The new partner ZS + W has quotient ZR + G and
the four required integral Bézout coefficients. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockTriangular (matNeg)
open RationalIntegralBlocks (integerRect integer_add)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D P T S R Z W F G p : PTm n}

theorem patched_pair (ord : Γ ⊢[PRAAx] orderData E e d D) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iw : Γ ⊢[PRAAx] integerRect W d one) (ip : Γ ⊢[PRAAx] integerRect P d one)
    (iF : Γ ⊢[PRAAx] integerRect F d one) (ig : Γ ⊢[PRAAx] integerRect G d one)
    (ts : Γ ⊢[PRAAx] matEq (algMul E d T S) (scaleMat (natCode p) R d one) d one)
    (rp : Γ ⊢[PRAAx] matEq Z (algMul E d R P) d one)
    (split : Γ ⊢[PRAAx] matEq (matAdd Z W d one) e d one)
    (zw : Γ ⊢[PRAAx] matEq (algMul E d Z W) (scaleMat (natCode p) F d one) d one)
    (tw : Γ ⊢[PRAAx] matEq (algMul E d T W) (scaleMat (natCode p) G d one) d one) :
    let S' := matAdd (algMul E d Z S) W d one
    let R' := matAdd (algMul E d Z R) G d one
    let H := algMul E d F (matSub (matAdd Z (matAdd e e d one) d one) S d one)
    let I := matNeg (algMul E d F P) d one
    Γ ⊢[PRAAx] kernelPair E e d T S' R' p H I W (algMul E d Z P) := by
  have comm := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have gz := quotient_interchange comm hp tw zw
  have bez := patched_bezout comm base ord.andE₂.andE₂.andE₁ is' iz iw ip iF rp split zw gz
  exact ipra_and [it,integer_add (integer_product base iz is') iw,
    integer_add (integer_product base iz ir) ig,hp,patched_product Z comm ts tw,bez]

#print axioms patched_pair

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
