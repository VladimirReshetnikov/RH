import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Restricting a column to a single metric block

Adding one copy of H to the block diagonal adds exactly the
energy of the new slice. Positivity makes the prefix energies
monotone, including when the block width is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalAlgebra (add_commutative)
open RationalArgmin (rationalEq rationalLE subst_rationalLE reflexive transitive)
open RationalArithmetic (add)
open RationalBlockMatrices (subMat)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_add_congr)
open RationalKroneckerProduct (symmetric_matKron)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalOrderLaws (rationalLE_of_add_nonneg)
open RationalOrthogonalBasis (subMat_full)
open RationalPositiveDefiniteEquivalence (quadForm_congr_matEq quadForm_blockDiagMat
  positivePivots_blockMetric symmetric_identityMat)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm quadForm_congr_vec quadForm_nonneg)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open private matKron_id_succ_blockDiag from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_energy_step (H z i h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (blockMetric H (succ i) h) z (succ i*h))
      (add (quadForm (blockMetric H i h) z (i*h)) (quadForm H (subMat z (i*h) zero h one) h)) := by
  refine rationalEq_trans (rationalEq_of_eq
    (RationalPositiveDefiniteEquivalence.quadForm_congr_dim (succ_mul i h))) ?_
  exact ipra_chain rationalEq_trans [
    quadForm_congr_matEq (matKron_id_succ_blockDiag H i h),
    quadForm_congr_vec (matEq_vcat_subMat z (i*h) h one),
    quadForm_blockDiagMat (blockMetric H i h) H _ _ (i*h) h,
    rationalEq_add_congr (quadForm_congr_vec (subMat_full z (i*h) one)) (rationalEq_refl _)]

private theorem block_energy_extend (H z U h d : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H h) (hp : Γ ⊢[PRAAx] positivePivots H h) :
    Γ ⊢[PRAAx] rationalLE (quadForm (blockMetric H U h) z (U*h))
      (quadForm (blockMetric H (U+d) h) z ((U+d)*h)) := by
  ipra_induct d using [subst_rationalLE,subst_quadForm,subst_blockMetric]
  · ipra_rw [add_zero] using [subst_rationalLE,subst_quadForm,subst_blockMetric]
    exact reflexive _
  ipra_step [ih] with [hs,hp] using [subst_rationalLE,subst_quadForm,subst_blockMetric,
    subst_symmetric,subst_positivePivots]
  ipra_rw [add_succ] using [subst_rationalLE,subst_quadForm,subst_blockMetric]
  exact transitive ih (rationalLE_of_add_nonneg (quadForm_nonneg _ _ _ hs hp)
    (rationalEq_symm (block_energy_step _ _ _ _)))

theorem block_energy_le (H z U h i : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H h) (hp : Γ ⊢[PRAAx] positivePivots H h)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] rationalLE (quadForm H (subMat z (i*h) zero h one) h)
      (quadForm (blockMetric H U h) z (U*h)) := by
  have pos := quadForm_nonneg (blockMetric H i h) z (i*h)
    (symmetric_matKron _ _ _ _ (symmetric_identityMat i) hs)
    (positivePivots_blockMetric H i h hs hp)
  have last := rationalLE_of_add_nonneg pos (rationalEq_trans
    (rationalEq_of_eq (add_commutative _ _)) (rationalEq_symm (block_energy_step H z i h)))
  ipra_rw [eq_add_of_le hi] using [subst_rationalLE,subst_quadForm,subst_blockMetric]
  exact transitive last (block_energy_extend H z _ h _ hs hp)

#print axioms block_energy_step
#print axioms block_energy_le

end LeanProofs.IPRA.Analysis.RationalBlockRank
