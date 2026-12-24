import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorSolution
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Factoring a product of two shifted squares

Write W = I − V and H = WV. Then V²W² = H². When V is a projector
modulo q, the single quotient H/q is integral. Keeping one copy of H
in the factor makes the remaining divisibility test linear in H. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_add integer_identity
  primeSolution subst_primeSolution solution_integer)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalModuleLength (scaleMat_pPow_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (pPow_one)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (inRegAlg isRatAlg inRegAlg_add inRegAlg_mul
  inRegAlg_scale inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q V S m E e : PTm n}

def shifted (q V S m : PTm n) :=
  matAdd (scaleMat (natCode q) S m m) (matMul V V m m m) m m

def shiftedSquare (q V m : PTm n) := shifted q V (identityMat m) m

def defect (V m : PTm n) := matMul (complement V m) V m m m

def offset (V S m : PTm n) :=
  matSub (matMul S (complement V m) m m m) (complement V m) m m

def factor (q V S m : PTm n) :=
  let W := complement V m
  matAdd (matAdd (matMul V V m m m) (matMul S (shiftedSquare q W m) m m m) m m)
    (matMul (primeSolution q W V m m m) (defect V m) m m m) m m

ipra_subst shifted [subst_matAdd,subst_scaleMat,subst_natCode,subst_matMul]
ipra_subst shiftedSquare [subst_shifted,subst_identityMat]
ipra_subst defect [subst_matMul,subst_complement]
ipra_subst offset [subst_matSub,subst_matMul,subst_complement]
ipra_subst factor [subst_matAdd,subst_matMul,subst_shiftedSquare,subst_complement,
  subst_primeSolution,subst_defect]

theorem shiftedSquare_integer (q : PTm n) (iv : Γ ⊢[PRAAx] integerRect V m m) :
    Γ ⊢[PRAAx] integerRect (shiftedSquare q V m) m m :=
  integer_add (integer_scale q (integer_identity m)) (integer_mul iv iv)

theorem shiftedSquare_regular (q : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m V) :
    Γ ⊢[PRAAx] inRegAlg E e m (shiftedSquare q V m) :=
  inRegAlg_add (inRegAlg_scale (natCode q) (inRegAlg_id E e m alg)) (inRegAlg_mul alg reg reg)

theorem factor_integer (hq : Γ ⊢[PRAAx] prime q) (iv : Γ ⊢[PRAAx] integerRect V m m)
    (iS : Γ ⊢[PRAAx] integerRect S m m) (proj : Γ ⊢[PRAAx] projects q V m) :
    Γ ⊢[PRAAx] integerRect (factor q V S m) m m := by
  have iw := complement_integer iv
  exact integer_add (integer_add (integer_mul iv iv) (integer_mul iS (shiftedSquare_integer q iw)))
    (integer_mul (solution_integer hq iw iv proj) (integer_mul iw iv))

theorem shift_product (V S m : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] matEq
      (matMul (shifted q V S m) (shiftedSquare q (complement V m) m) m m m)
      (scaleMat (natCode q) (factor q V S m) m m) m m := by
  have hz : Γ ⊢[PRAAx] matEq
      (scaleMat (natCode q) (primeSolution q (complement V m) V m m m) m m)
      (defect V m) m m := by
    have h := scaleMat_pPow_pInvPow q one (defect V m) m m hq
    ipra_rw [pPow_one q] at h using [subst_matEq,subst_scaleMat]
    exact h
  unfold defect complement at hz
  unfold factor shiftedSquare shifted defect complement
  ipra_mat_expr [hz]

theorem factor_difference (q V S m : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (factor q V S m) (identityMat m) m m)
      (matSub (matAdd
        (matAdd (scaleMat (natCode q) S m m)
          (matMul (primeSolution q (complement V m) V m m m) (defect V m) m m m) m m)
        (matMul (offset V S m) (complement V m) m m m) m m)
        (matAdd (defect V m) (defect V m) m m) m m) m m := by
  unfold factor shiftedSquare shifted offset defect complement
  ipra_mat_expr

#print axioms subst_shifted
#print axioms subst_shiftedSquare
#print axioms subst_defect
#print axioms subst_offset
#print axioms subst_factor
#print axioms shiftedSquare_integer
#print axioms shiftedSquare_regular
#print axioms factor_integer
#print axioms shift_product
#print axioms factor_difference

end LeanProofs.IPRA.Analysis.RationalResidueProjector
