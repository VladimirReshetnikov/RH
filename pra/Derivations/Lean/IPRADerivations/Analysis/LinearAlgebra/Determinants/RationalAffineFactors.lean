import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalAffineWordCell
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAffineMatrix
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalAffineProduct

/-! # Reading affine factors in the determinant expansion

The digit in column k selects the same row in the two fixed matrices.
The rational product for one permutation word therefore represents
the zeroth difference of the corresponding affine product. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianScalarDeterminant (factorBody factorData factor_body_at subst_factorData)
open RationalArithmetic (represents)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalRepresentations (scalar_congr)
open RationalScalarDeterminantGaussianEmbedding (rawProduct)
open RowVariation (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_at (P Q d : PTm 1) (r i k y : PTm n)
    (hp : Γ ⊢[PRAAx] integerMatrix (inst1 P y) (inst1 d y))
    (hq : Γ ⊢[PRAAx] integerMatrix (inst1 Q y) (inst1 d y))
    (hk : Γ ⊢[PRAAx] lt k (inst1 d y)) :
    Γ ⊢[PRAAx] represents (inst2 factorBody k (factorData
      (line (inst1 P y) (inst1 Q y) (inst1 d y) i) (inst1 d y) (wordCode (inst1 d y) r)))
      (entry (coeff P d) k (pairT r y) + ZT.ofNat i * entry (coeff Q d) k (pairT r y)) one := by
  have row := digit_bound _ (wordCode (inst1 d y) r) _ hk
  refine scalar_congr (factor_body_at _ _ _ _).eqSymm ?_ (.eqRefl _) (cell_line i hp hq row hk)
  ipra_zlc -coeff_at P d k r y - 𝔞 i * coeff_at Q d k r y

theorem word_product (P Q d : PTm 1) (r i y : PTm n)
    (hp : Γ ⊢[PRAAx] integerMatrix (inst1 P y) (inst1 d y))
    (hq : Γ ⊢[PRAAx] integerMatrix (inst1 Q y) (inst1 d y)) :
    Γ ⊢[PRAAx] represents (rawProduct (line (inst1 P y) (inst1 Q y) (inst1 d y) i)
      (inst1 d y) (wordCode (inst1 d y) r))
      (AffineDifference.D (coeff P d) (coeff Q d) (inst1 d y) (inst1 d y) zero i (pairT r y)) one := by
  refine RationalAffineProduct.product_represents _ _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,hq] using
    [subst_integerMatrix,subst_factorData,subst_line,subst_inst1,subst_wordCode,subst_pairT]
  exact factor_at _ _ _ _ _ _ _ hp hq hk

#print axioms factor_at
#print axioms word_product

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
