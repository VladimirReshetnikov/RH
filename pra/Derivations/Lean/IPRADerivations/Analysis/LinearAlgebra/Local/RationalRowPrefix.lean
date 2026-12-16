import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSignedBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Extracting signed coefficients of an integral row -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalRowPrefix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat)
open RationalBlockTriangular (matEq_hcatMat)
open RationalDivision (rationalEq_of_eq rationalEq_recode rationalEq_trans rationalEq_symm)
open RationalIntegerNormalization (integerCode normalize subst_normalize)
open RationalIntegralBlocks (integerRect integer_at)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (subMat_full)
open RationalSignedBlock (entry)
open RationalSignedInteger (normalize_one)
open RationalSingleBlock (one_by_one single_at)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def «prefix» (W k : PTm n) := subMat W zero zero one k
def coeff (W j : PTm n) := numeratorOf (cell W zero j)

ipra_subst «prefix» [subst_subMat]

theorem subst_coeff {m : ℕ} (σ : Fin n → PTm m) (W j : PTm n) :
    ZT.subst σ (coeff W j) = coeff (Syn.subst σ W) (Syn.subst σ j) := by
  simp only [coeff,subst_numeratorOf,subst_cell,PTm.subst_zero]

theorem full (W m : PTm n) : Γ ⊢[PRAAx] matEq («prefix» W m) W one m :=
  subMat_full W one m

theorem signed_value {x : PTm n} (den : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] rationalEq x (integerCode (numeratorOf x)) := by
  refine rationalEq_trans (rationalEq_symm (rationalEq_recode x)) (rationalEq_of_eq ?_)
  change Γ ⊢[PRAAx] normalize (numeratorOf x) (denominatorOf x) ≐ integerCode (numeratorOf x)
  ipra_rw [den] using [subst_normalize,subst_numeratorOf]
  exact normalize_one _

theorem split {W m j : PTm n} (iw : Γ ⊢[PRAAx] integerRect W one m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq («prefix» W (j+one))
      (hcatMat («prefix» W j) (entry (coeff W j)) one j one) one (j+one) := by
  refine matEq_trans (full _ _) (matEq_trans (matEq_hcat_subMat W one j one)
    (matEq_hcatMat (matEq_refl _ one j) (one_by_one ?_)))
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have e := (subMat_at W zero j one one zero zero hz hz).eqTrans
    (cell_congr (.eqRefl W) (zero_add zero) (add_zero j))
  exact rationalEq_congr e.eqSymm (single_at _).eqSymm (signed_value (integer_at iw hz hj))

#print axioms full
#print axioms split

end LeanProofs.IPRA.Analysis.RationalRowPrefix
