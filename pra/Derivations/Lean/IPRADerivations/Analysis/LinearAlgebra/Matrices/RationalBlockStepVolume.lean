import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRank

/-! # The contribution of one field pivot to the image determinant -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockAlgebraDeterminant
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_refl rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power power_succ subst_power)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A u v h W i st : PTm n}

def volume (A W u v h st : PTm n) :=
  let m := u*h
  let P := matMul A (fstT st) m (v*h) m
  rationalEq (determinant (onImage (blockMetric W u h) P m) m)
    (power (determinant W h) (sndT st))

ipra_subst volume [subst_rationalEq,subst_determinant,subst_onImage,subst_blockMetric,
  subst_matMul,subst_fstT,subst_power,subst_sndT]

theorem advance_volume (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hi : Γ ⊢[PRAAx] lt i v)
    (old : Γ ⊢[PRAAx] good E a A u v h i st)
    (ih : Γ ⊢[PRAAx] volume A W u v h st) :
    Γ ⊢[PRAAx] volume A W u v h (step A u v h i st) := by
  let C := fstT st
  let Z := residual A C u v h i
  let m := u*h
  let k := v*h
  let X := matMul A (selector v h i) m k h
  let P := matMul A C m k m
  let D := matSub (identityMat m) P m m
  let B := pivotLeft Z u h
  have alg := isRatField_comm field
  have hz := residual_field alg.andE₁ ha old.andE₁ hi
  have idem := old.andE₂.andE₂.andE₁
  have act := reg_commute_column alg hw hz
  unfold step
  ipra_rcases lt_or_eq_of_le (firstBlockPivot_le Z u h) as hit | miss
    with [field,hz,idem,act,ih]
  · have inv := (pivot_success field hz hit).andE₂
    have res := residual_fixed X h idem
    have lz := matEq_trans (matMul_assoc B D Z h m m h)
      (matEq_trans (matMul_congr_right B h m h res.andE₂) inv)
    have det := det_step (extend_eq A C (selector v h i) B m k h) res.andE₁ act lz
    ipra_rw [sel_zero (eqb_of_ne (Common.ne_of_lt hit))] using [subst_volume]
    unfold volume
    dsimp only
    ipra_rw [fst_pair,snd_pair] using [subst_rationalEq,subst_determinant,subst_onImage,
      subst_matMul,subst_power]
    exact rationalEq_trans det (rationalEq_trans
      (rationalEq_multiply_congr ih (rationalEq_refl _))
      (rationalEq_symm (rationalEq_of_eq (power_succ _ _))))
  ipra_rw [sel_one (eqb_of_eq miss)] using [subst_volume]
  exact ih

#print axioms advance_volume

end LeanProofs.IPRA.Analysis.RationalBlockRank
