import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaleTests

/-! # Transport between two scaled actions on increasing fillings

Compute the inverse test by taking inverses in the original fibres.
The product in each fibre and the ratio of the scalar weights can
be tested for integrality before any matrix of minors is formed. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction
  (fillingValid retainedFillingCount subst_retainedFillingCount)
open GaussianFillingAction (operator_inverse)
open RationalActionScale (scale_product integral_scaled)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq multiply_reciprocal_left)
open RationalDeterminantPrimeIntegral (integral)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D d C A G t s u : PTm n}

def scaled (D d A s : PTm n) :=
  let b := retainedFillingCount D d
  scaleMat s (action D A d) b b

def change (D d C A G t s u : PTm n) :=
  let b := retainedFillingCount D d
  matMul (matMul (scaled D d C t) (scaled D d A s) b b b)
    (scaled D d (inverse D G d) (reciprocal u)) b b b

ipra_subst scaled [subst_scaleMat,subst_action,subst_retainedFillingCount]
ipra_subst change [subst_scaled,subst_matMul,subst_inverse,subst_reciprocal,subst_retainedFillingCount]

theorem action_left_inverse (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] independent D G d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] matEq (matMul (action D (inverse D G d) d) (action D G d) b b b)
      (identityMat b) b b :=
  RationalGaussianProduct.right_inverse (action_embeds D (inverse D G d) d hd)
    (action_embeds D G d hd) (operator_inverse _ _ _ _ hd (inverse_columns D G d h))

theorem scaled_left_inverse (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] independent D G d) (hu : Γ ⊢[PRAAx] nonzero u) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] matEq (matMul (scaled D d (inverse D G d) (reciprocal u))
      (scaled D d G u) b b b) (identityMat b) b b :=
  matEq_trans (scale_product _ _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left u hu))
      (action_left_inverse hd h)) (scaleMat_one _ _ _))

theorem change_eq (C A t s : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] independent D G d) (hu : Γ ⊢[PRAAx] nonzero u) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] matEq (matMul (scaled D d C t) (scaled D d A s) b b b)
      (matMul (change D d C A G t s u) (scaled D d G u) b b b) b b := by
  intro b
  let W := matMul (scaled D d C t) (scaled D d A s) b b b
  exact matEq_symm (matEq_trans (matMul_assoc W _ _ b b b b)
    (matEq_trans (matMul_congr_right W b b b (scaled_left_inverse hd h hu)) (matMul_id_right W b b)))

theorem change_integral (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (ha : Γ ⊢[PRAAx] integralInputs p D (product D (product D C A d) (inverse D G d) d) d)
    (hs : Γ ⊢[PRAAx] integral p (multiply (multiply t s) (reciprocal u))) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] integralRect p (change D d C A G t s u) b b := by
  intro b
  let X := scaled D d (inverse D G d) (reciprocal u)
  have e := matEq_trans (scale_product (Γ := Γ) t s (action D C d) (action D A d) b b b)
    (scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) (action_product D C A d hd))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_left X b b b e)
    (integral_scaled hp hs (integral_product D _ _ d hp hd ha))

#print axioms scaled_left_inverse
#print axioms change_eq
#print axioms change_integral

end LeanProofs.IPRA.Analysis.RationalFillingAction
