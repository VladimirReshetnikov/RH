import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRadicalLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing

/-! # A uniform integral lift for the radical equation

For a fixed splitting the clearing exponent depends only on the action,
the splitting data and the prime. Integral labels may be chosen later,
including after a local change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalEntryExpansion
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalPrimeSplitting (summand resolved subst_resolved)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K m h t p X : PTm n}

private def responseBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  response (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

private theorem body_at (K m h t X : PTm n) :
    Γ ⊢[PRAAx] inst2 responseBody X (pairT (pairT K m) (pairT h t)) ≐ response K m h t X := by
  ipra_eval! [responseBody,subst_response]

def responseExp (p K m h t : PTm n) :=
  uniform responseBody p m m (m*h) (m*h) (pairT (pairT K m) (pairT h t))

ipra_subst responseExp [subst_uniform,subst_pairT]

private theorem response_expands (X : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K) (out : Γ ⊢[PRAAx] resolved E a K m h t) :
    Γ ⊢[PRAAx] expands responseBody (pairT (pairT K m) (pairT h t)) X m m (m*h) (m*h) := by
  unfold expands
  ipra_enter [hi] with [alg,hk,out] using [subst_pairT,subst_increment,subst_resolved,
    subst_isCommRatAlg,subst_isBlockAlgMat]
  unfold increment
  refine matEq_trans (matEq_of_eq (body_at _ _ _ _ _)) ?_
  refine matEq_trans (response_sum alg hk out (prefix_succ _ hi)) ?_
  exact matEq_symm (matAdd_congr_matEq (matEq_of_eq (body_at _ _ _ _ _))
    (scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) (matEq_of_eq (body_at _ _ _ _ _))))

theorem response_cleared (hp : Γ ⊢[PRAAx] prime p) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K) (out : Γ ⊢[PRAAx] resolved E a K m h t)
    (hx : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] cleared p (responseExp p K m h t) (response K m h t X) (m*h) (m*h) := by
  refine uniform_clearing hp hx ?_ (response_expands X alg hk out) ?_
  · refine matEq_trans (matEq_of_eq (body_at K m h t _)) ?_
    exact matEq_trans (response_congr alg hk out (prefix_zero X m m)) (response_zero alg hk out)
  refine matEq_trans (matEq_of_eq (body_at K m h t _)) ?_
  exact response_congr alg hk out (prefix_full X m m)

theorem integral_response (hp : Γ ⊢[PRAAx] prime p) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K) (out : Γ ⊢[PRAAx] resolved E a K m h t)
    (hx : Γ ⊢[PRAAx] integralRect p X m m) :
    let b := m*h
    let H := natCode (pw p (responseExp p K m h t))
    let D := scaleMat H (response K m h t X) b b
    Γ ⊢[PRAAx] integralRect p D b b ⋏ isBlockAlgMat E a m m h D ⋏
      inRadical (summand K m h t) D b ⋏
      matEq (matAdd (matMul K D b b b) (scaleMat H (label K m h t X) b b) b b)
        (matMul D K b b b) b b := by
  intro b H D
  ipra_obtain ⟨mem,rad,eq⟩ := response_spec alg hk out X
  refine .andI (response_cleared hp alg hk out hx) (.andI (isBlockAlgMat_scale H mem)
    (.andI (radical_scale H rad) ?_))
  unfold D b
  ipra_mat_expr [matEq_symm eq]

#print axioms response_cleared
#print axioms integral_response

end LeanProofs.IPRA.Analysis.RationalRadicalConjugacy
