import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicVariation
import IPRADerivations.Analysis.RationalArithmetic.RationalAddCancellation

/-! # The rational Newton identity

Project the variation in the direction of the matrix itself to
the real coordinate. Retaining the index as a multiplier makes
the cost of division at a finite prime explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCharacteristicVariation (buffer subst_buffer)
open GaussianRationalCharacteristicPolynomial (polynomial)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRightMapCode (right_map_square)
open RationalAlgebra (add_commutative add_congr multiply_commutative)
open RationalArithmetic (add multiply multiply_guard)
open RationalDivision (subtract subtract_after_add subtract_congr)
open RationalGaussianEmbedding (scalarZero embed_congr)
open RationalGaussianProduct (product_code standard trace_embedding unit)
open RationalGaussianRealPart (real_zero real_add real_product)
open RationalMatrixAlgebra (matMul identityMat)
open RationalMatrixTraceAndProjectors (matTrace_id)
open RationalNormalForm (normalize_fixed_point)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m j : PTm n}

private theorem real_natScale (j x : PTm n) :
    Γ ⊢[PRAAx] fstT (natScale j x) ≐ multiply (natCode j) (fstT x) := by
  have e := (GaussianCharacteristicVariation.trace_identity (Γ := Γ) j).eqSymm.eqTrans
    ((trace_embedding (unit j)).eqSymm.eqTrans (embed_congr (matTrace_id j)))
  refine (congrFst ((natScale_as_product j x).eqTrans
    ((qmul_congr e (.eqRefl x)).eqTrans (qmul_commutative _ _)))).eqTrans ?_
  exact (real_product _ _).eqTrans (multiply_commutative _ _)

theorem newton_zero (A : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] add (value A (matMul A (identityMat m) m m m) m j)
      (multiply (natCode j) (coeff A m j)) ≐ scalarZero := by
  have e := (product_code (standard (Γ := Γ) A m m) (unit m)).eqTrans (right_map_square _ _ _)
  have h := congrFst (GaussianCharacteristicVariation.newton (matrix A m m) hj)
  refine Prf.eqTrans ?_ (h.eqTrans real_zero)
  refine Prf.eqTrans ?_ (real_add _ _).eqSymm
  refine add_congr ?_ (real_natScale j _).eqSymm
  unfold value
  ipra_rw [e] using [subst_fstT,subst_entry,subst_buffer]

theorem newton_scaled (A : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] subtract scalarZero (value A (matMul A (identityMat m) m m m) m j) ≐
      multiply (natCode j) (coeff A m j) := by
  let b := value A (matMul A (identityMat m) m m m) m j
  let c := multiply (natCode j) (coeff A m j)
  have eq := (add_commutative (Γ := Γ) c b).eqTrans (newton_zero A hj)
  exact ipra_chain [subtract_congr eq.eqSymm (.eqRefl b),subtract_after_add c b,
    normalize_fixed_point c (multiply_guard _ _)]

#print axioms newton_zero
#print axioms newton_scaled

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
