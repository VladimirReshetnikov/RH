import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSingleSample
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockRead

/-! # Restricting a sampled functional to one block -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open RationalArgmin (rationalEq_congr)
open RationalFirstBlock (block block_bound read_block)
open RationalGaussianEmbedding (embed subst_embed)
open RationalMatrixAlgebra (matMul subst_matMul)

variable {m : ℕ} {Γ : List (Fm PTm m)} {n h d s : PTm m}

/-- The input column is supported on one block. The sum needs only the h
entries of that block, in their original order. -/
theorem sample_block_sum (Z : PTm 3) (j x G : PTm m)
    (hs : Γ ⊢[PRAAx] lt s n) (dim : Γ ⊢[PRAAx] d ≐ n*h) (t : PTm 2) (y : PTm m)
    (terms : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      inst2 t (var 0) (Syn.shift y) ≐ qmul
        (inst3 Z (Syn.shift s*Syn.shift h+var 0) (Syn.shift j) (Syn.shift x))
        (embed (cell (Syn.shift G) (var 0) zero)))) :
    Γ ⊢[PRAAx] sampleSum Z d j x (matMul (block n h s) G d h one) ≐
      GaussianRationalFiniteSum.sum t h y := by
  refine (sample_sum Z d j x (matMul (block n h s) G d h one)).eqSymm.eqTrans
    ((complexDot_matrix (realSamples Z d j x) (imagSamples Z d j x) d (block n h s) h G).eqTrans ?_)
  apply complexDot_sum t y
  ipra_enter [hi] with [hs,dim] using [subst_cell,subst_embed,subst_qmul,subst_matMul,
    RationalFirstBlock.subst_block,subst_realSamples,subst_imagSamples,subst_inst2]
  have bound := block_bound hs dim hi
  refine (terms.allOpen.wk.impE hi).eqTrans (product_read _ ?_ ?_)
  · exact rationalEq_congr (.eqRefl _) (realSamples_at Z _ _ bound) (read_block _ hs dim hi)
  · exact rationalEq_congr (.eqRefl _) (imagSamples_at Z _ _ bound) (read_block _ hs dim hi)

/-- On a block of scaled samples the common scalar leaves the sum exactly. -/
theorem sample_block_scaled (Z W : PTm 3) (j x G a y c : PTm m)
    (hs : Γ ⊢[PRAAx] lt s n) (dim : Γ ⊢[PRAAx] d ≐ n*h)
    (values : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      inst3 Z (Syn.shift s*Syn.shift h+var 0) (Syn.shift j) (Syn.shift x) ≐
        qmul (Syn.shift c) (inst3 W (var 0) (Syn.shift a) (Syn.shift y)))) :
    Γ ⊢[PRAAx] sampleSum Z d j x (matMul (block n h s) G d h one) ≐
      qmul c (sampleSum W h a y G) := by
  refine (sample_block_sum Z j x G hs dim (GaussianRationalFiniteSum.multiplyBody (sampleTerm W))
    (pairT c (pairT a (pairT y G))) ?_).eqTrans
    (GaussianRationalFiniteSum.sum_multiply (sampleTerm W) c h (pairT a (pairT y G)))
  ipra_enter [hi] using [subst_cell,subst_embed,subst_qmul,subst_inst2,subst_inst3,subst_pairT]
  have e := values.allOpen.wk.impE hi
  exact (GaussianRationalFiniteSum.multiply_body_at (sampleTerm W) _ _ _).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (sampleTerm_at W _ _ _ _)).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
        (GaussianRationalSyntheticDivision.qmul_congr e.eqSymm (.eqRefl _))))

#print axioms sample_block_sum
#print axioms sample_block_scaled

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
