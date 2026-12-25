import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTowerSeed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKrylovTransport
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseLastColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalAlgebra

/-! # Field transfer for the cyclotomic power table

In degree one the algebra is already a field. In higher degree the
comparison with a known field only needs a nonsingular Krylov matrix
and the relation on the last column of multiplication by X. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField rank_one_field)
open RationalCyclicAction (power)
open RationalKrylovMatrix (krylov)
open RationalMatrixAlgebra (matEq matMul)
open RationalPrimeValuation (nonzero)
open RationalRegularTransport (field_of_lastColumn)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P F a T X : PTm n}

theorem base_field_one (hP : Γ ⊢[PRAAx] le one P) (dim : Γ ⊢[PRAAx] phi P ≐ one) :
    Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P) := by
  have alg : Γ ⊢[PRAAx] isCommRatAlg (baseTable P) (stdCol (phi P) zero) (phi P) :=
    cyclotomic_algebra hP
  ipra_rw [dim] at alg using [subst_isCommRatAlg,subst_stdCol]
  ipra_rw [dim] using [subst_isRatField,subst_stdCol]
  exact rank_one_field alg

theorem base_field_of_lastPower (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (fld : Γ ⊢[PRAAx] isRatField F a (phi P)) (reg : Γ ⊢[PRAAx] inRegAlg F a (phi P) T)
    (pj : Γ ⊢[PRAAx] nonzero (determinant (krylov T X (phi P)) (phi P)))
    (last : Γ ⊢[PRAAx] matEq (matMul (power T (phi P) (phi P)) X (phi P) (phi P) one)
      (matMul (krylov T X (phi P)) (lastPower P) (phi P) (phi P) one) (phi P) one) :
    Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P) :=
  field_of_lastColumn (cyclotomic_algebra hP) (base_power hP) hd fld reg pj last

#print axioms base_field_one
#print axioms base_field_of_lastPower

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
