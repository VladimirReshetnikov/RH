import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticGramAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Recovering Gram images at a pair of block indices

Read the packed array at row r and column s. For the trace form of
a star algebra the Gram operator itself has regular blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Foundations.BlockCoordinates (coordinate unpack_label)
open RationalBlockAlgebraDeterminant
open RationalKroneckerProduct (lt_factor_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regular_gram {E a C U h Y : PTm n}
    (alg : Γ ⊢[PRAAx] isStarAlg E a C h)
    (det : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a U U h Y) :
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h (blockGram (basisTraceGram E C h) Y U h) :=
  isBlockAlgMat_matMul alg.andE₁.andE₁
    (isBlockAlgMat_congr_matEq (starAdjoint_eq_rectMetricAdjoint _ _ _ _ _ det)
      (isBlockAlgMat_starAdjoint alg det reg)) reg

theorem block_images_at (Y V : PTm 2) (H U h x i j r s : PTm n)
    (e : Γ ⊢[PRAAx] equalBlocks Y V H U h x i j)
    (hr : Γ ⊢[PRAAx] lt r U) (hs : Γ ⊢[PRAAx] lt s U) :
    let G := fun t => blockGram H (inst2 Y t x) U h
    let v := fun t => translated (inst2 V s (pairT t x)) (U*h)
    let u := stdCol (U*h) (s*h)
    Γ ⊢[PRAAx] matEq (imageBlock (G i) u U h r) (imageBlock (G j) u U h r) h one ⋏
      matEq (imageBlock (G i) (v i) U h r) (imageBlock (G j) (v j) U h r) h one := by
  let k := r*U+s
  have hk := Order.mul_add_lt_mul hr hs
  have a : Γ ⊢[PRAAx] equalBlocksAt Y V H U h x i j k := by
    ipra_elim e at k with [hk] using [equalBlocks,subst_equalBlocksAt]
  have pos := lt_factor_right hk
  have p := unpack_label hs (div_mod_at (x := k) pos).andE₂ (coordinate k U (Common.one_le_of_pos pos))
  dsimp only [equalBlocksAt,referenceBlock,shiftedBlock] at a
  ipra_rw [←p.andE₁,←p.andE₂] at a using [subst_matEq,subst_imageBlock,subst_blockGram,
    subst_stdCol,subst_translated,subst_inst2,subst_pairT]
  exact a

#print axioms regular_gram
#print axioms block_images_at

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
