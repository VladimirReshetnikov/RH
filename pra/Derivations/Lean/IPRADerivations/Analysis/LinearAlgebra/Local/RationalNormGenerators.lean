import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnAdjustment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormRelation

/-! # Two elementary inputs to a norm relation

For an integral multiplication matrix J the column J e has norm
equal to the absolute determinant of J. Assign the entire norm to
the distinguished factor, leaving a residual factor of one.
The unit case uses the original code of the identity column e. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open RationalAbsoluteProduct (abs_congr)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect integer_mul integer_regular)
open RationalLocalInversion (scaleMat_one)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg inRegAlg_id regRep algCoords)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m J : PTm n}

theorem norm_coordinates (base : Γ ⊢[PRAAx] integerBasis E m)
    (ie : Γ ⊢[PRAAx] integerRect e m one)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m J) (ij : Γ ⊢[PRAAx] integerRect J m m) :
    Γ ⊢[PRAAx] norm E m (algCoords J e m) ≐ weight J m := by
  have x := absolute_weight (integer_regular base (integer_mul ij ie))
  have eq := abs_congr (determinant_congr_matEq J (regRep E m (algCoords J e m)) m reg)
  exact natCode_inj (rationalEq_trans (rationalEq_symm x)
    (rationalEq_trans (rationalEq_symm eq) (absolute_weight ij)))

theorem generator_relation (q : PTm n) (base : Γ ⊢[PRAAx] integerBasis E m)
    (ie : Γ ⊢[PRAAx] integerRect e m one)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m J) (ij : Γ ⊢[PRAAx] integerRect J m m) :
    Γ ⊢[PRAAx] normRelation q E e m J e (algCoords J e m) (weight J m) one one := by
  have val := (norm_coordinates base ie reg ij).eqTrans (Common.mul_one_right _).eqSymm
  unfold normRelation
  exact ipra_and [reg,ie,integer_mul ij ie,val,coprime_one q,coprime_one q,
    matEq_symm (scaleMat_one _ _ _)]

theorem unit_relation (q : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one) :
    Γ ⊢[PRAAx] normRelation q E e m (identityMat m) e e one one one := by
  have val := (norm_unit alg base ie).eqTrans (one_mul one).eqSymm
  have eq := matEq_trans (Γ := Γ) (matMul_id_left e m one) (matEq_symm (scaleMat_one _ _ _))
  unfold normRelation
  exact ipra_and [inRegAlg_id _ _ _ alg,ie,ie,val,coprime_one q,coprime_one q,eq]

#print axioms norm_coordinates
#print axioms generator_relation
#print axioms unit_relation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
