import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianRowTest

/-! # Entry bounds from the standard columns of a Gaussian row test -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianRationalReciprocal (bound_congr)
open RationalEmbeddedLength (entries)
open RationalGaussianEmbedding (embed_equal embed_congr bounded_abs_iff)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq_at cell_congr)
open RationalMatrixMagnitude (entries_of_cells)
open RationalNegacyclic (integer_standard)
open RationalRowEvaluation (value represents_dot radius)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {U V Q L Δ : PTm 1}

private theorem standard_entries {R d : PTm 1} (ir : integerRect R one d ∈ theory M x)
    (basis : ∀ j, lt j d ∈ theory M x → le (zabs (value R d (stdCol d j))) L ∈ theory M x) :
    entries R one d L ∈ theory M x := by
  apply entries_of_cells
  intro i j hi hj
  ipra_derive [ir,hi,hj,b := basis j hj]
  have col := matEq_at (matMul_stdCol R one d j hj) (le_refl one) (le_refl one)
  have eq := (colOfMat_at R j one zero (le_refl one)).eqTrans
    (cell_congr (.eqRefl R) (Order.eq_zero_of_lt_one hi).eqSymm (.eqRefl j))
  exact (bounded_abs_iff _ _ (le_refl one)).iffMp
    (bound_congr ((embed_equal _ _ col).eqTrans (embed_congr eq)) (.eqRefl _) (.eqRefl _)
      ((radius (represents_dot ir (integer_standard hj)) L).iffMpr b))

theorem GaussianRowTest.entries (t : GaussianRowTest M x p U V Q L Δ) :
    entries U one p.d L ∈ theory M x ∧ entries V one p.d L ∈ theory M x := by
  refine ⟨standard_entries t.realRow ?_,standard_entries t.imagRow ?_⟩
  · intro j hj
    ipra_derive [h := t.bound j hj]
    exact le_congr (zabs_congr (eval_re_code (value U p.d (stdCol p.d j))
      (value V p.d (stdCol p.d j)))) (.eqRefl _) (le_trans (le_add_right _ _) h)
  · intro j hj
    ipra_derive [h := t.bound j hj]
    exact le_congr (zabs_congr (eval_im_code (value U p.d (stdCol p.d j))
      (value V p.d (stdCol p.d j)))) (.eqRefl _) (le_trans (le_add_left _ _) h)

#print axioms GaussianRowTest.entries

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
