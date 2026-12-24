import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortMultiple

/-! # Changing an integral matrix by a multiple of a square

Write |det L| = t u and B = L + t² Z. The scaled inverse W of L
gives W B = t H for H = u I + t W Z. Hence L H = u B. This
exhibits an integral multiplier congruent to u I modulo t. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.Analysis.RationalSquarePerturbation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalBorderScale (border subst_border)
open RationalCoprimeKernel (adjugate_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (adj weight subst_adj integral)
open RationalIntegralBlocks (integer_add integer_border integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right scaleMat_add)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode subst_natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L B Z m t u : PTm n}

def multiplier (L Z m t u : PTm n) :=
  matAdd (border u m) (scaleMat (natCode t) (matMul (adj L m) Z m m m) m m) m m

ipra_subst multiplier [subst_matAdd,subst_border,subst_scaleMat,subst_natCode,subst_matMul,subst_adj]

theorem integer (t u : PTm n) (il : Γ ⊢[PRAAx] integerMatrix L m)
    (iz : Γ ⊢[PRAAx] integerMatrix Z m) (nz : Γ ⊢[PRAAx] nonzero (determinant L m)) :
    Γ ⊢[PRAAx] integerMatrix (multiplier L Z m t u) m :=
  integer_add (integer_border u m) (integer_scale t (integer_mul (integral il nz) iz))

theorem scale_square (X t p q : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (t*t)) X p q)
      (scaleMat (natCode t) (scaleMat (natCode t) X p q) p q) p q :=
  matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply t t).eqSymm) (matEq_refl X p q))
    (matEq_symm (scaleMat_scaleMat (natCode t) (natCode t) X p q))

theorem image (il : Γ ⊢[PRAAx] integerMatrix L m) (nz : Γ ⊢[PRAAx] nonzero (determinant L m))
    (det : Γ ⊢[PRAAx] weight L m ≐ t*u)
    (shift : Γ ⊢[PRAAx] matEq B (matAdd L (scaleMat (natCode (t*t)) Z m m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (adj L m) B m m m)
      (scaleMat (natCode t) (multiplier L Z m t u) m m) m m := by
  let W := adj L m
  have correction := matEq_trans (scaleMat_mul_left (Γ := Γ) (natCode (t*t)) W Z m m m)
    (scale_square _ t m m)
  exact ipra_chain matEq_trans [
    matMul_congr_right W m m m shift,
    matMul_add_right W L _ m m m,
    matAdd_congr_matEq (adjugate_mul il nz det) correction,
    matEq_symm (scaleMat_add (natCode t) (border u m) _ m m)]

theorem relation (il : Γ ⊢[PRAAx] integerMatrix L m)
    (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (det : Γ ⊢[PRAAx] weight L m ≐ t*u)
    (shift : Γ ⊢[PRAAx] matEq B (matAdd L (scaleMat (natCode (t*t)) Z m m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul L (multiplier L Z m t u) m m m) (scaleMat (natCode u) B m m) m m := by
  have nz : Γ ⊢[PRAAx] nonzero (determinant L m) :=
    le_congr (.eqRefl _) det.eqSymm (Common.one_le_mul _ _ ht hu)
  exact RationalShortMultiple.cancel il nz ht det (image il nz det shift)

#print axioms integer
#print axioms scale_square
#print axioms image
#print axioms relation

end LeanProofs.IPRA.Analysis.RationalSquarePerturbation
