import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Integrality of conjugate basis elements

Each regular representation entry is a normalized finite sum.
This lets integrality of the explicit product C Eᵢ C transfer
across rational matrix equality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalFiniteSum (sum_well_formed)
open RationalMatrixAlgebra
open RationalNormalForm (subst_wellFormed)
open RationalResidualBlock (integer_of_matEq)
open RationalStarAlgebraTraceForm (isStarAlg isStarAlg_conj_at colOfMat regRep regRep_at
  regRepBody subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h i : PTm n}

theorem wellFormedRect_regRep (E h x : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (regRep E h x) h h := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi,hj] using [subst_regRep,subst_cell,subst_wellFormed]
  exact wellFormed_congr (regRep_at _ _ _ _ _ hi hj) (sum_well_formed regRepBody _ _)

theorem integer_star_basis (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (ie : Γ ⊢[PRAAx] integerMatrix (entry E i) h)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] integerMatrix (regRep E h (colOfMat C i h)) h :=
  integer_of_matEq (wellFormedRect_regRep E h _) (matEq_symm (isStarAlg_conj_at star hi))
    (integer_mul ic (integer_mul ie ic))

#print axioms wellFormedRect_regRep
#print axioms integer_star_basis

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
