import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualWitness
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectGram

/-! # Recovering divisibility through an integral dual frame -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalBorderScale (border)
open RationalDeterminantOrder (dualWitness dual_bounds)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_identity integral_of_integer)
open RationalKernelProduct (cancel_left)
open RationalLatticeBox (gram_integral)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T X W N m k r p : PTm n} {s : ZT n}

theorem dual_action (A k : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant T m))
    (eq : Γ ⊢[PRAAx] matEq (matMul T W m m m) (border N m) m m) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode N) A m k)
      (matMul W (matMul T A m m k) m m k) m k := by
  apply cancel_left nz
  refine matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (matEq_symm ?_)
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ eq) ?_)
  exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _))

theorem recover_gram (hp : Γ ⊢[PRAAx] prime p)
    (st : Γ ⊢[PRAAx] symmetric T m) (w : Γ ⊢[PRAAx] dualWitness T X m r N)
    (ix : Γ ⊢[PRAAx] integerRect X r m) (good : Γ ⊢[PRAAx] neg (dvd p N))
    (h : Γ ⊢[PRAAx] bound p (matMul T A m m k) m k s) :
    Γ ⊢[PRAAx] bound p A m k s := by
  have nz := symmetric_positive_nonzero T m st (dual_bounds st w).andE₁
  have iw := integral_of_integer hp (gram_integral (integer_identity r) ix)
  exact unscale hp (natural_unit hp w.andE₁ good)
    (of_equal hp (dual_action A k nz w.andE₂.andE₁) (integral_left hp iw h))

#print axioms dual_action
#print axioms recover_gram

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
