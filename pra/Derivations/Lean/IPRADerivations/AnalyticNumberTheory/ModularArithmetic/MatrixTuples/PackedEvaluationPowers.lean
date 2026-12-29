import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral

/-! # Evaluating powers with an arbitrary integral right factor

At each step the same field-linear matrix acts on the left.
Consequently the right factor need only be integral, and the
precision is independent of the exponent. A factor whose reading
is scalar supplies a single term of a scalar polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalMatrixAlgebra
open RationalMatrixHorner (integralRect_scalarMat)
open RationalMatrixScaling (scalarMat scaleMat scaleMat_eq_mul_right)
open RationalMatrixValuation (modAt subst_modAt transAt eqAt congrAt leftAt symmAt)
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow rationalEvaluation subst_rationalEvaluation)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L K D m s : PTm n}

theorem rationalEvaluation_power_product (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (id : Γ ⊢[PRAAx] integralRect p D (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K) :
    Γ ⊢[PRAAx] modAt p k
      (matMul (power (rationalEvaluation m h u L K) m j) (rationalEvaluation m h u L D) m m m)
      (rationalEvaluation m h u L (matMul (power K (m*h) j) D (m*h) (m*h) (m*h))) m m := by
  ipra_binduct j using [subst_modAt,subst_matMul,subst_power,subst_rationalEvaluation]
  · ipra_rw* [power_zero] using [subst_modAt,subst_matMul,subst_rationalEvaluation]
    exact eqAt hp (matEq_trans (matMul_id_left _ _ _)
      (matEq_symm (rationalEvaluation_congr m h u L (matMul_id_left _ _ _))))
  ipra_step [ih] with [hp,hk,alg,row,ik,id,mem] using [Fermat.subst_prime,subst_isCommRatAlg,
    subst_unitBasisEigenrow,subst_integralRect,subst_isBlockAlgMat,subst_modAt,subst_matMul,
    subst_power,subst_rationalEvaluation]
  ipra_scope i _ _ shifting [m,h,u,L]
  ipra_rw* [power_succ] using [subst_modAt,subst_matMul,subst_rationalEvaluation]
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ik
  have prod := integralRect_matMul _ _ _ _ _ _ hp (power_integral _ _ _ i hp ik) id
  exact congrAt hp (transAt hp (leftAt hp iv ih) (rationalEvaluation_mul hp hk alg row ik prod mem))
    (matMul_assoc _ _ _ _ _ _ _)
    (rationalEvaluation_congr m' h' u' L' (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

theorem rationalEvaluation_power_scalar (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (id : Γ ⊢[PRAAx] integralRect p D (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (e : Γ ⊢[PRAAx] modAt p k (rationalEvaluation m h u L D) (scalarMat s m) m m) :
    Γ ⊢[PRAAx] modAt p k (scaleMat s (power (rationalEvaluation m h u L K) m j) m m)
      (rationalEvaluation m h u L (matMul (power K (m*h) j) D (m*h) (m*h) (m*h))) m m := by
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ik
  have step := leftAt hp (power_integral _ _ _ j hp iv) (symmAt hp e)
  exact transAt hp (congrAt hp step (scaleMat_eq_mul_right _ _ _ _) (matEq_refl _ _ _))
    (rationalEvaluation_power_product j hp hk alg row ik id mem)

theorem rationalEvaluation_scaled_power (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (hs : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p s) :
    Γ ⊢[PRAAx] modAt p k (scaleMat s (power (rationalEvaluation m h u L K) m j) m m)
      (rationalEvaluation m h u L (scaleMat s (power K (m*h) j) (m*h) (m*h))) m m := by
  have id := integralRect_scalarMat (m*h) hp hs
  have e := rationalEvaluation_of_scalar hp hk row id (matEq_refl _ _ _)
  exact congrAt hp (rationalEvaluation_power_scalar j hp hk alg row ik id mem e)
    (matEq_refl _ _ _) (rationalEvaluation_congr m h u L (matEq_symm (scaleMat_eq_mul_right _ _ _ _)))

#print axioms rationalEvaluation_power_product
#print axioms rationalEvaluation_power_scalar
#print axioms rationalEvaluation_scaled_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
