import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockColumnEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRegularEquality

/-! # A complete equality test for the regular Gram data

Every reference block records only the image of the unit. Regularity
reconstructs the whole operator from these images. The second array
records all coordinates of each translated image directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockMatrices (sameColumnBlocks subst_subMat matEq_column_of_blocks
  sameColumnBlocks_of_matEq sameColumnBlocks_at)
open RationalKroneckerProduct (kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translatedImage (Y V : PTm 2) (H U h x i s : PTm n) :=
  let G := blockGram H (inst2 Y i x) U h
  matMul G (translated (inst2 V s (pairT i x)) (U*h)) (U*h) (U*h) one

ipra_subst translatedImage [subst_matMul,subst_blockGram,subst_inst2,subst_translated,subst_pairT]

def equalImages (Y V : PTm 2) (H U h x i j : PTm n) :=
  let t := fun r : PTm n => Syn.shift r
  let col := fun r => translatedImage Y V (t H) (t U) (t h) (t x) (t r) (var 0)
  Fm.all (lt (var 0) (t U) ⟶ matEq (col i) (col j) (t U*t h) one)

ipra_subst equalImages [subst_matEq,subst_translatedImage]

def equalGramData (Y V : PTm 2) (H U h x i j : PTm n) :=
  matEq (blockGram H (inst2 Y i x) U h) (blockGram H (inst2 Y j x) U h) (U*h) (U*h) ⋏
    equalImages Y V H U h x i j

ipra_subst equalGramData [subst_matEq,subst_blockGram,subst_inst2,subst_equalImages]

theorem gram_data_of_blocks (Y V : PTm 2) (E a H U h x i j : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (l : Γ ⊢[PRAAx] isBlockAlgMat E a U U h (blockGram H (inst2 Y i x) U h))
    (r : Γ ⊢[PRAAx] isBlockAlgMat E a U U h (blockGram H (inst2 Y j x) U h))
    (e : Γ ⊢[PRAAx] equalBlocks Y V H U h x i j) :
    Γ ⊢[PRAAx] equalGramData Y V H U h x i j := by
  refine .andI (matEq_of_unit_block_columns hh unit l r ?_) ?_
  · unfold sameUnitBlockColumns
    ipra_enter [hp,hq] with [e] using [subst_matEq,subst_unitBlockColumn,subst_blockGram,
      subst_inst2,subst_equalBlocks]
    exact (block_images_at Y V _ _ _ _ _ _ _ _ e hp hq).andE₁
  unfold equalImages
  ipra_enter [hq] with [e,hh] using [subst_matEq,subst_translatedImage,subst_equalBlocks]
  apply matEq_column_of_blocks hh
  unfold sameColumnBlocks
  ipra_enter [hp] with [e,hq] using [subst_matEq,subst_subMat,subst_translatedImage,subst_equalBlocks]
  exact (block_images_at Y V _ _ _ _ _ _ _ _ e hp hq).andE₂

theorem equal_images_at (Y V : PTm 2) (H U h x i j s : PTm n)
    (e : Γ ⊢[PRAAx] equalImages Y V H U h x i j) (hs : Γ ⊢[PRAAx] lt s U) :
    Γ ⊢[PRAAx] matEq (translatedImage Y V H U h x i s) (translatedImage Y V H U h x j s) (U*h) one := by
  ipra_elim e at s with [hs] using [equalImages,subst_matEq,subst_translatedImage]

theorem blocks_of_gram_data (Y V : PTm 2) (H U h x i j : PTm n)
    (e : Γ ⊢[PRAAx] equalGramData Y V H U h x i j) :
    Γ ⊢[PRAAx] equalBlocks Y V H U h x i j := by
  unfold equalBlocks
  ipra_enter [hk] with [e] using [subst_equalBlocksAt,subst_equalGramData]
  ipra_scope k _ _ shifting [U,h]
  have hp := kron_quo_lt hk
  have hq := (div_mod_at (x := k) (lt_factor_right hk)).andE₂
  have a := matEq_matMul e.andE₁ (matEq_refl (stdCol (U'*h') (rem k U'*h')) _ one)
  have b := equal_images_at Y V _ _ _ _ _ _ _ e.andE₂ hq
  exact .andI (sameColumnBlocks_at (sameColumnBlocks_of_matEq a) hp)
    (sameColumnBlocks_at (sameColumnBlocks_of_matEq b) hp)

theorem gram_data_iff (Y V : PTm 2) (E a H U h x i j : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (l : Γ ⊢[PRAAx] isBlockAlgMat E a U U h (blockGram H (inst2 Y i x) U h))
    (r : Γ ⊢[PRAAx] isBlockAlgMat E a U U h (blockGram H (inst2 Y j x) U h)) :
    Γ ⊢[PRAAx] Fm.iff (equalBlocks Y V H U h x i j) (equalGramData Y V H U h x i j) :=
  .iffI (.impI (gram_data_of_blocks Y V E a H U h x i j hh.wk unit.wk l.wk r.wk .hyp0))
    (.impI (blocks_of_gram_data Y V H U h x i j .hyp0))

#print axioms gram_data_of_blocks
#print axioms equal_images_at
#print axioms blocks_of_gram_data
#print axioms gram_data_iff

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
