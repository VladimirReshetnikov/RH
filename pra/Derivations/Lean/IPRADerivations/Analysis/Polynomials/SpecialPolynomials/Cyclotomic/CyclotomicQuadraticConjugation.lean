import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticConjugationChange
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerActionGrid

/-! # Conjugation in the paired cyclotomic power basis

The outer coordinate reverses the cyclotomic powers. Each adjacent
pair of inner coordinates is conjugated in the quadratic order. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra (matMul matEq identityMat)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalQuadratic (outerChange outer_conjugation conjugation subst_conjugation
  actionGrid conjugation_grid)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P J C U : PTm n}

def pairedConjugation (P : PTm n) :=
  matKron (rationalInversePowers P) conjugation (phi P) (phi P) two two

ipra_subst pairedConjugation [subst_matKron,subst_rationalInversePowers,subst_conjugation,phi]

theorem paired_conjugation (nz : Γ ⊢[PRAAx] nonzero (determinant J (phi P)))
    (tr : Γ ⊢[PRAAx] matEq (matMul J (rationalInversePowers P) (phi P) (phi P) (phi P))
      (matMul U J (phi P) (phi P) (phi P)) (phi P) (phi P))
    (shape : Γ ⊢[PRAAx] matEq C (matKron U conjugation (phi P) (phi P) two two)
      (phi P*two) (phi P*two)) :
    Γ ⊢[PRAAx] matEq (outerChange (ratInv J (phi P)) C J (phi P)) (pairedConjugation P)
      (phi P*two) (phi P*two) :=
  outer_conjugation (ratInv_mul_left _ _ nz) tr shape

/-- Conjugating the quadratic coefficients again leaves the scalar inverse-power action. -/
theorem paired_inverse_grid (a b : ZT n) (P : PTm n) :
    let m := phi P
    let k := m*two
    Γ ⊢[PRAAx] actionGrid inversePowers a b
      (matMul (pairedConjugation P) (blockMetric conjugation m two) k k k) P m m :=
  conjugation_grid (RationalMatrixAlgebra.matEq_refl (pairedConjugation P) _ _)
    (inverse_powers_grid a b P)

#print axioms subst_pairedConjugation
#print axioms paired_conjugation
#print axioms paired_inverse_grid

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
