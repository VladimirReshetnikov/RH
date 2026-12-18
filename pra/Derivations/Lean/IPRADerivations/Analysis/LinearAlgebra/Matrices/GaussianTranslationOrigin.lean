import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFilteredTranslation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInterleaveAction
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # The Gram discrepancy is the translation discrepancy at the origin

At the identity the raw error is the Gram error whenever the model
takes the value one there. This argument uses only equality after
realification, so rational codes need not be canonical. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous hiding total subst_total
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (inverse_at)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_order)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr subst_rationalEq transitive)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_trans)
open RationalEnergyComparison (cancel_scale)
open RationalKroneckerProduct (matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalPermutationMatrix (matrix_at subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U T K : PTm 2}
  {N m W s u t q p d f i x y b D : PTm n} {side : Bool}

theorem RationalProjectedEnergy.Regular.pointAction_origin (d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := Simultaneous.total q p d f
    Γ ⊢[PRAAx] matEq (inst2 (pointAction (permutation true)) zero (pairT N (args q p d f)))
      (identityMat N) N N := by
  intro N
  refine matEq_trans (matEq_of_eq (pointAction_at _ _ _ _)) ?_
  unfold matEq matEqRow N
  ipra_enter [hi,hj] with [hq,hp] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_matrix,subst_rationalEq,subst_cell,subst_identityMat]
  have e := (permutes_ranks hq hp (le_trans (Common.one_le_succ _) hi)).andE₂.andE₂.andE₁
  exact rationalEq_of_eq ((matrix_at _ _ hi hj).eqTrans (cell_congr (.eqRefl _)
    ((congrInst2 _ (zero_product hq hp hi).eqSymm (.eqRefl _)).eqTrans (inverse_at _ _ _ _ _ e hi))
    (.eqRefl _)))

namespace GaussianMatrixEnergy

theorem error_origin (W : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (inst2 U zero u) (identityMat m) m m)
    (ht : Γ ⊢[PRAAx] matEq (realified (inst2 T zero t) s s) (identityMat (s*two)) (s*two) (s*two)) :
    let H := identityMat m
    let X := inst2 (errors U T) zero (errorData H W m s u t)
    Γ ⊢[PRAAx] matEq (realified X s s) (realified (gramError H W m s) s s) (s*two) (s*two) := by
  dsimp only
  ipra_rw [errors_at] using [subst_matEq,subst_realified]
  refine matEq_trans (matEq_symm (realizes_sub (compressed_realified _ _ _ _ _) (matEq_refl _ _ _)))
    (matEq_trans (matSub_congr_matEq ?_ ht) (gramError_realified _ _ _ _))
  refine matMul_congr_left _ _ _ _ (matEq_trans (matMul_congr_right _ _ _ _ ?_) (matMul_id_right _ _ _))
  exact matEq_trans (matKron_congr_matEq hu (matEq_refl _ _ _)) (RationalKroneckerProduct.matKron_id m two)

private theorem shorten {a : PTm n} (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode (N*D)) a) (natCode s)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) a) (natCode s) := by
  apply cancel_scale hn
  refine rationalLE_congr (multiply_associative _ _ _) (natCode_multiply _ _).eqSymm ?_
  refine transitive (rationalLE_congr (multiply_congr (natCode_multiply N D).eqSymm (.eqRefl _))
    (.eqRefl _) h) ?_
  exact natCode_order _ _ (le_congr (one_mul s) (.eqRefl _) (mul_le_mul_right s hn))

theorem translation_at_origin
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (hu : Γ ⊢[PRAAx] matEq (inst2 U zero u) (identityMat m) m m)
    (ht : Γ ⊢[PRAAx] matEq (realified (inst2 T zero t) s s) (identityMat (s*two)) (s*two) (s*two))
    (h : Γ ⊢[PRAAx] translationEntries (errors U T) (factor side) (inst2 T i t) s
      (Simultaneous.total q p d f) i (errorData (identityMat m) W m s u t)
      (args q p d f) (args q p d f) D) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (total (compressedDifference U T W m s u t i) s s))
      (natCode s) := by
  have hn := total_pos d f hq hp
  have hit := (factor_at side q p d f zero).eqTrans (factor_zero side d f hq hp)
  have bound := shorten hn (total_of_small_entries (translationEntries_at h hn hit))
  ipra_rw [permutation_zero hq hp hi] at bound using [subst_rationalLE,subst_multiply,subst_total,
    subst_residual,subst_inst2]
  let H := identityMat m
  let e := errorData H W m s u t
  let X := inst2 (errors U T) i e
  let V := inst2 T i t
  have cmp := total_of_realified (matEq_trans (realified_residual V (inst2 (errors U T) zero e) X s)
    (matEq_trans (matSub_congr_matEq (matMul_congr_right _ _ _ _ (error_origin W hu ht))
      (matEq_refl _ _ _)) (matEq_symm (realified_residual V (gramError H W m s) X s))))
  have orig := gram_cancellation (Γ := Γ) (X := X) (s := s) V (compressed H W H m s)
    (compressed H W (inst2 U i u) m s) (by
      unfold X e
      ipra_rw [errors_at] using [subst_matEq,subst_realified]
      exact matEq_refl _ _ _)
  exact rationalLE_congr (multiply_rationalEq_congr (rationalEq_refl _) (rationalEq_trans cmp orig))
    (.eqRefl _) bound

theorem gram_of_translations
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] matEq (inst2 U zero u) (identityMat m) m m)
    (ht : Γ ⊢[PRAAx] matEq (realified (inst2 T zero t) s s) (identityMat (s*two)) (s*two) (s*two))
    (h : Γ ⊢[PRAAx] retainedTranslations side U T K W m s q p d f b u t x y) :
    Γ ⊢[PRAAx] retainedGram U T K W m s q p d f b u t x y := by
  unfold retainedGram
  ipra_enter [hi,hx,hy] with [hq,hp,hu,ht,h] using [Simultaneous.subst_total,subst_inst2,
    subst_factorRank,subst_compressedDifference,subst_rationalLE,subst_natCode,subst_multiply,
    subst_total,subst_matEq,subst_identityMat,subst_realified,subst_retainedTranslations]
  exact translation_at_origin hq hp hi hu ht (retainedTranslations_at h hi hx hy)

#print axioms RationalProjectedEnergy.Regular.pointAction_origin
#print axioms error_origin
#print axioms translation_at_origin
#print axioms gram_of_translations

end GaussianMatrixEnergy

end LeanProofs.IPRA.Analysis
