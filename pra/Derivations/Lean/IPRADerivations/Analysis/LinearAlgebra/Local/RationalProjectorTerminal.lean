import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorResidue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Quotients for a principal residue projector

If JV vanishes modulo q, so does J(qI + V²). For JK = qI take the
quotients by q on complementary projectors. Their product recovers
the same factor as the product of the two shifted squares. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockRank (regular_comm)
open RationalCoprimeResidue (prime_multiple)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_identity integral_of_integer primeSolution
  prime_solution solution_integer)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalLocalModuleLength (pInvPow peDivRect_congr_matEq peDivRect_matAdd
  peDivRect_matMul_left scaleMat_pInvPow_pPow scaleMat_pPow_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixValuation (pPow_one)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg isCommRatAlg inRegAlg inRegAlg_mul inRegAlg_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q J K V U m E e : PTm n}

theorem shifted_divisible (hq : Γ ⊢[PRAAx] prime q) (ij : Γ ⊢[PRAAx] integerRect J m m)
    (iv : Γ ⊢[PRAAx] integerRect V m m) (kill : Γ ⊢[PRAAx] orthogonal q J V m) :
    Γ ⊢[PRAAx] orthogonal q J (shiftedSquare q V m) m :=
  peDivRect_congr_matEq hq (matMul_add_right _ _ _ _ _ _)
    (peDivRect_matAdd hq (peDivRect_matMul_left hq (integral_of_integer hq ij)
      (prime_multiple hq (dvd_refl q) (integer_identity m))) (kills_left hq iv kill))

theorem shifted_quotient_integer (hq : Γ ⊢[PRAAx] prime q) (ij : Γ ⊢[PRAAx] integerRect J m m)
    (iv : Γ ⊢[PRAAx] integerRect V m m) (kill : Γ ⊢[PRAAx] orthogonal q J V m) :
    Γ ⊢[PRAAx] integerRect (primeSolution q J (shiftedSquare q V m) m m m) m m :=
  solution_integer hq ij (shiftedSquare_integer q iv) (shifted_divisible hq ij iv kill)

theorem shifted_quotient_regular (q : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (rj : Γ ⊢[PRAAx] inRegAlg E e m J) (rv : Γ ⊢[PRAAx] inRegAlg E e m V) :
    Γ ⊢[PRAAx] inRegAlg E e m (primeSolution q J (shiftedSquare q V m) m m m) :=
  inRegAlg_scale (pInvPow q one) (inRegAlg_mul alg rj (shiftedSquare_regular q alg rv))

theorem primeSolution_scaled (J B m r s : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] matEq (matMul J B m r s)
      (scaleMat (natCode q) (primeSolution q J B m r s) m s) m s := by
  have eq := scaleMat_pPow_pInvPow q one (matMul J B m r s) m s hq
  ipra_rw [pPow_one q] at eq using [subst_matEq,subst_scaleMat]
  exact matEq_symm eq

theorem terminal_product (hq : Γ ⊢[PRAAx] prime q) (alg : Γ ⊢[PRAAx] isCommRatAlg E e m)
    (rk : Γ ⊢[PRAAx] inRegAlg E e m K) (ru : Γ ⊢[PRAAx] inRegAlg E e m U)
    (fac : Γ ⊢[PRAAx] matEq (matMul J K m m m)
      (scaleMat (natCode q) (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] matEq
      (matMul (primeSolution q J (shiftedSquare q (complement U m) m) m m m)
        (primeSolution q K (shiftedSquare q U m) m m m) m m m)
      (factor q U (identityMat m) m) m m := by
  let B := shiftedSquare q (complement U m) m
  let Y := primeSolution q K (shiftedSquare q U m) m m m
  let F := factor q U (identityMat m) m
  have comm := regular_comm alg (shiftedSquare_regular q alg.andE₁ (complement_regular alg.andE₁ ru))
    (shifted_quotient_regular q alg.andE₁ rk ru)
  have solve := prime_solution (shiftedSquare q U m) m hq fac
  have prod := matEq_trans (matMul_replace_right J m comm)
    (matEq_trans (matMul_replace_left B m solve) (shift_product U (identityMat m) m hq))
  have cancel := scaleMat_pInvPow_pPow q one F m m hq
  ipra_rw [pPow_one q] at cancel using [subst_matEq,subst_scaleMat]
  exact matEq_trans (scaleMat_mul_right (pInvPow q one) (matMul J B m m m) Y m m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) prod) cancel)

#print axioms shifted_divisible
#print axioms shifted_quotient_integer
#print axioms shifted_quotient_regular
#print axioms primeSolution_scaled
#print axioms terminal_product

end LeanProofs.IPRA.Analysis.RationalResidueProjector
