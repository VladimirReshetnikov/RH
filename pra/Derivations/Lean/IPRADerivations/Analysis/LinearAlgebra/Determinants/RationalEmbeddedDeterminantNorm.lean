import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Squared modulus of a determinant with rational entries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding

open_ipra
open GaussianRationalMetric (qnormSq)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open RationalArithmetic (multiply multiply_guard)
open RationalDivision (multiply_recode_left multiply_recode_right multiply_zero_right add_zero_right)
open RationalGaussianEmbedding (embed)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_embed (a : PTm n) :
    Γ ⊢[PRAAx] qnormSq (embed a) ≐ multiply a a := by
  refine (RationalAlgebra.add_congr
    ((RationalAlgebra.multiply_congr (fst_pair _ _) (fst_pair _ _)).eqTrans
      ((multiply_recode_left _ _).eqTrans (multiply_recode_right _ _)))
    ((RationalAlgebra.multiply_congr (snd_pair _ _) (snd_pair _ _)).eqTrans
      (multiply_zero_right _))).eqTrans ((add_zero_right _).eqTrans ?_)
  exact RationalNormalForm.normalize_fixed_point _ (multiply_guard a a)

theorem embedded_determinant (A B m : PTm n)
    (cells : Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m) B m) :
    Γ ⊢[PRAAx] embed (determinant A m) ≐ scalarDet B m :=
  (determinant_embedding A m).eqTrans (scalar_det_congr _ _ _ cells)

theorem norm_determinant (A B m : PTm n)
    (cells : Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m) B m) :
    Γ ⊢[PRAAx] qnormSq (scalarDet B m) ≐ multiply (determinant A m) (determinant A m) := by
  ipra_rw [← embedded_determinant A B m cells] using [GaussianRationalMetric.subst_qnormSq]
  exact norm_embed _

#print axioms norm_embed
#print axioms norm_determinant

end LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding
