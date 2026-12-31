import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticCertificate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticDifferent
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRamifiedFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceFrobenius
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Core.Conjunction

/-! # Ramification at the prime quadratic discriminant

Taking T = −S gives T² = −d I. The error in the rank-one approximation
factors as S (I − e₀ L) = S T E₁₁, so the same product identity proves
divisibility of both matrices by d. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matNeg integralRect_matNeg)
open RationalCyclicAction (power power_succ)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_neg_left)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_right)
open RationalSignedInteger (subst_natCode)
open RationalStarAlgebraTraceForm (inRegAlg_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMatrixValuation

variable {p S T m a L E : PTm n}

theorem nilpotent_of_neg_multiple (hp : Γ ⊢[PRAAx] prime p)
    (st : Γ ⊢[PRAAx] primeMultiple p S (matNeg S m m) m)
    (i : Γ ⊢[PRAAx] integralRect p S m m) :
    Γ ⊢[PRAAx] nilpotentAt p (matNeg S m m) m two := by
  let U := matNeg S m m
  have sq : Γ ⊢[PRAAx] matEq (power U m two) (matNeg (matMul S U m m m) m m) m m :=
    ipra_chain matEq_trans [
      matEq_of_eq (power_succ U m one),
      matMul_congr_right U m m m (power_one U m),
      matMul_neg_left S U m m m]
  have prod := of_equal hp st (scaled_bound one hp (integralRect_identityMat p m hp))
  exact .andI (integralRect_matNeg _ _ _ _ hp i) (of_equal hp sq (neg_bound hp prod))

theorem projection_of_prime_multiple (hp : Γ ⊢[PRAAx] prime p)
    (st : Γ ⊢[PRAAx] primeMultiple p S T m) (ie : Γ ⊢[PRAAx] integralRect p E m m)
    (proj : Γ ⊢[PRAAx] matEq (matSub (identityMat m) (matMul a L m one m) m m)
      (matMul T E m m m) m m) :
    Γ ⊢[PRAAx] bound p (matSub S (matMul S (matMul a L m one m) m m m) m m) m m (ZT.ofNat one) := by
  refine of_equal hp ?_ (prime_bound hp st ie)
  exact ipra_chain matEq_trans [
    matSub_congr_matEq (matEq_symm (matMul_id_right S m m)) (matEq_refl _ _ _),
    matEq_symm (matMul_sub_right _ _ _ _ _ _), matMul_congr_right S m m m proj]

#print axioms nilpotent_of_neg_multiple
#print axioms projection_of_prime_multiple

end RationalMatrixValuation

namespace RationalQuadratic

open RationalMatrixValuation
open RationalTwoByTwo (at00 low)

variable {c d : PTm n}

private theorem first_row_integral {A : PTm n} (h : Γ ⊢[PRAAx] integralRect d A two two) :
    Γ ⊢[PRAAx] integralRect d A one two := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [h] using [subst_integralRect,subst_cell,subst_integral]
  exact integralRect_at h (lt_of_lt_of_le hi Common.one_le_two) hj

theorem different_multiple (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c) :
    Γ ⊢[PRAAx] primeMultiple d (different c) (matNeg (different c) two two) two := by
  unfold primeMultiple
  ipra_rw [pPow_code,Common.pw_one] using [subst_matEq,subst_scaleMat,subst_natCode]
  exact different_product disc

/-- The same table is S in dimension 2 × 2 and L = (1, 2c) in dimension 1 × 2. -/
theorem ramified_factor (hd : Γ ⊢[PRAAx] prime d) (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c) :
    Γ ⊢[PRAAx] (certificate c d).ramifiedFactor d (different c) (matNeg (different c) two two)
      (different c) two zero zero := by
  have reg := different_regular (Γ := Γ) c
  have st := different_multiple disc
  have is : Γ ⊢[PRAAx] integralRect d (different c) two two :=
    integral_of_integer hd (integer_different c)
  have ie : Γ ⊢[PRAAx] integralRect d secondProjection two two :=
    integral_of_integer hd integer_secondProjection
  have unit : Γ ⊢[PRAAx] rationalEq (cell (different c) zero zero) scalarOne :=
    rationalEq_of_eq (at00 _ _ _ _)
  exact ipra_and [reg,inRegAlg_neg reg,st,nilpotent_of_neg_multiple hd st is,is,
    low,low,unit,first_row_integral is,projection_of_prime_multiple hd st ie (different_projection c)]

#print axioms different_multiple
#print axioms ramified_factor

end RationalQuadratic

end LeanProofs.IPRA.Analysis
