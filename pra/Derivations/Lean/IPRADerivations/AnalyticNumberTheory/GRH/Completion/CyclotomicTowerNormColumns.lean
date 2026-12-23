import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormOrbit
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsConstantBridge
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling

/-! Pull a common coefficient multiplier through the determinant at every positive monic degree. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormColumns

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicRowsConstantBridge (rowList subst_rowList)
open CyclotomicTowerNormOrbit (scaled subst_scaled matrix_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values subst_values)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_multiply scalarZero rational_equal_of_embed)
open RationalMonicScalarNorm (norm norm_embedding embedded_matrix_matches_polynomial)
open CyclotomicTowerNormOrbit (table subst_table)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianScalarDeterminantColumnScaling (weightedColumns determinant_scale_columns)
open GaussianScalarDiagonalDeterminant (weightBody diagonalData subst_diagonalData weight_body_at weight_upper weight_prefix)
open private weightedRow from IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling
open private natural_power from IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantNorm
open RationalArgmin (rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "rows" => RationalRowSpanGaussianEmbedding.matrix
local notation "atZero" => embed scalarZero

theorem determinant (F G A f x t : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hF : Γ ⊢[PRAAx] rowShape F f zero)
    (hG : Γ ⊢[PRAAx] rowShape G f zero) (hA : Γ ⊢[PRAAx] rowShape A f zero)
    (h : Γ ⊢[PRAAx] scaled (values G f x) (values A f x) f t) :
    Γ ⊢[PRAAx] scalarDet (table F G f x) f ≐
      qmul (GaussianRationalReciprocal.power t f) (scalarDet (table F A f x) f) := by
  have all : Γ ⊢[PRAAx] weightedColumns weightBody (table F A f x) (table F G f x) f (diagonalData t f) := by
    unfold weightedColumns weightedRow
    ipra_enter [hr,hj] with [hf,hF,hG,hA,h] using [subst_scaled,subst_values,subst_rowShape,
      subst_table,subst_inst2,subst_cell,subst_diagonalData,subst_qmul,PTm.subst_zero]
    refine (matrix_cell _ _ _ _ _ _ _ _ hf hF hG hA h hr hj).eqTrans ?_
    exact qmul_congr ((weight_body_at _ _ _).eqTrans (weight_upper _ _ _ hj)).eqSymm (.eqRefl _)
  exact (determinant_scale_columns _ _ _ _ _ all).eqTrans
    (qmul_congr (weight_prefix t f f (le_refl f)) (.eqRefl _))

private theorem norm_at_zero (F G f : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hF : Γ ⊢[PRAAx] rowShape F f zero)
    (hG : Γ ⊢[PRAAx] rowShape G f zero) :
    Γ ⊢[PRAAx] embed (norm F G f) ≐ scalarDet (table (rows F f one) (rows G f one) f atZero) f :=
  (norm_embedding F G f).eqTrans (scalar_det_congr _ _ _
    (embedded_matrix_matches_polynomial F G f (.andI hf (.andI hF hG))))

def multiple (G A f R : PTm n) := scaled (rowList G f) (rowList A f) f (embed (natCode R))
ipra_subst multiple [RationalGaussianEmbedding.subst_embed]

theorem scalar_norm (F G A f R : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hF : Γ ⊢[PRAAx] rowShape F f zero)
    (hG : Γ ⊢[PRAAx] rowShape G f zero) (hA : Γ ⊢[PRAAx] rowShape A f zero)
    (h : Γ ⊢[PRAAx] multiple G A f R) :
    Γ ⊢[PRAAx] rationalEq (norm F G f) (RationalArithmetic.multiply (natCode (pw R f)) (norm F A f)) := by
  have shape (P : PTm n) := RationalBivariateGaussianEmbedding.embedded_row_shape (Γ := Γ) P f zero
  have det := determinant _ _ _ _ atZero (embed (natCode R)) hf (shape F) (shape G) (shape A) h
  exact rational_equal_of_embed _ _ ((norm_at_zero F G f hf hF hG).eqTrans (det.eqTrans
    ((qmul_congr (natural_power R f) (norm_at_zero F A f hf hF hA).eqSymm).eqTrans
      (embed_multiply _ _).eqSymm)))

#print axioms determinant
#print axioms scalar_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormColumns
