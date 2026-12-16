import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Dividing a matrix by a positive natural number

The computed quotient is locally integral whenever the matrix admits
an integral quotient at the prime in question. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDivision (reciprocal subst_reciprocal positive_nonzero multiply_reciprocal_left
  multiply_reciprocal_right rationalEq_of_eq rationalEq_refl)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_scaleMat scaleMat_congr_matEq
  scaleMat_one wellFormedRect_scaleMat)
open RationalMatrixAlgebra
open private positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (M A m : PTm n) := scaleMat (reciprocal (natCode M)) A m m

ipra_subst quotient [subst_scaleMat, subst_reciprocal, subst_natCode]

theorem recover (M A m : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode M) (quotient M A m) m m) A m m := by
  have inv := multiply_reciprocal_right _ (positive_nonzero (positive_natCode_of_pos M hm))
  exact matEq_trans (scaleMat_scaleMat _ _ A m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq inv) (matEq_refl A m m)) (scaleMat_one A m m))

theorem quotient_of_multiple (M A B m : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) B m m) A m m) :
    Γ ⊢[PRAAx] matEq (quotient M A m) B m m := by
  have inv := multiply_reciprocal_left _ (positive_nonzero (positive_natCode_of_pos M hm))
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm h)) ?_
  exact matEq_trans (scaleMat_scaleMat _ _ B m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq inv) (matEq_refl B m m)) (scaleMat_one B m m))

theorem integral_of_multiple (p M A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one M) (h : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) B m m) A m m)
    (int : Γ ⊢[PRAAx] integralRect p B m m) :
    Γ ⊢[PRAAx] integralRect p (quotient M A m) m m :=
  integralRect_congr_matEq p _ B m m hp (wellFormedRect_scaleMat _ A m m)
    (quotient_of_multiple M A B m hm h) int

#print axioms recover
#print axioms quotient_of_multiple
#print axioms integral_of_multiple

end LeanProofs.IPRA.Analysis.RationalLocalQuotient
