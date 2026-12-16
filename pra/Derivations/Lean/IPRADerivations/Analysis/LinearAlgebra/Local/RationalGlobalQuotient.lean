import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Integral pairing quotients from one global lift

The same integral coordinates and correction work at every prime.
The finite denominator test then proves integrality of the quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matNeg matAdd_congr_matEq
  matAdd_neg_cancel matAdd_zero_right)
open RationalDeterminantPrimeIntegral (primeTests integerMatrix integer_of_prime_tests)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalMetricPairing (pairing subst_pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A J N S Y K M a m : PTm n}

theorem difference_of_sum {B C : PTm n} (h : Γ ⊢[PRAAx] matEq A (matAdd B C a m) a m) :
    Γ ⊢[PRAAx] matEq C (matSub A B a m) a m := by
  have rearrange := matEq_trans h (matAdd_comm B C a m)
  refine matEq_symm (matEq_trans (matSub_congr_matEq rearrange (matEq_refl B a m)) ?_)
  exact matEq_trans (matAdd_assoc C B (matNeg B a m) a m)
    (matEq_trans (matAdd_congr_matEq (matEq_refl C a m) (matAdd_neg_cancel B a m))
      (matAdd_zero_right C a m))

theorem global_pairing (hm : Γ ⊢[PRAAx] le one M)
    (ij : Γ ⊢[PRAAx] integerRect J a a) (inn : Γ ⊢[PRAAx] integerRect N a m)
    (is : Γ ⊢[PRAAx] integerRect S a a) (iy : Γ ⊢[PRAAx] integerRect Y a m)
    (cong : Γ ⊢[PRAAx] matEq (identityMat a) (matAdd K (scaleMat (natCode M) S a a) a a) a a)
    (eq : Γ ⊢[PRAAx] matEq (matSub (pairing J N Y a m)
      (pairing J N (matMul K Y a a m) a m) m m) A m m) :
    Γ ⊢[PRAAx] integerMatrix (quotient M A m) m := by
  have diff := difference_of_sum cong
  apply integer_of_prime_tests
  ipra_enter [_bound,hp] with [hm,ij,inn,is,iy,diff,eq] using
    [primeTests,subst_quotient,subst_prime,subst_integralRect,subst_integerRect,subst_matEq,
      subst_scaleMat,subst_natCode,subst_matSub,subst_identityMat,subst_pairing,subst_matMul]
  exact integral_of_lift hp hm (.andI (integral_of_integer hp ij)
    (.andI (integral_of_integer hp inn) (.andI (integral_of_integer hp is)
      (.andI (integral_of_integer hp iy) (.andI diff eq)))))

#print axioms global_pairing

end LeanProofs.IPRA.Analysis.RationalLocalQuotient
