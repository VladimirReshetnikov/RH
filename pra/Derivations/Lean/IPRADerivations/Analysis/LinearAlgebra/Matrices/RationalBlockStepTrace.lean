import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic
import IPRADerivations.Analysis.Polynomials.Determinants.ErrorBounds.GaussianPolynomialDeterminantNorm

/-! # The weighted trace of one block pivot

If a weight acts on the residual columns Z by W, a successful
pivot adds exactly tr W to the weighted trace. The left inverse
of Z cancels the added columns under cyclic rotation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open GaussianPolynomialDeterminantNorm (natural_scale_succ)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply subst_multiply)
open RationalBlockAlgebraDeterminant (firstBlockPivot_le isRatField isRatField_comm isBlockAlgMat)
open RationalBlockTriangular (matAdd)
open RationalDivision (rationalEq_trans rationalEq_add_congr rationalEq_refl rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTraceAndProjectors (matSub matTrace subst_matTrace matTrace_congr_matEq matTrace_add)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A u v h W i st : PTm n}

def weightedCount (A W u v h st : PTm n) :=
  let m := u*h
  let P := matMul A (fstT st) m (v*h) m
  rationalEq (matTrace (matMul (blockMetric W u h) P m m m) m)
    (multiply (natCode (sndT st)) (matTrace W h))

ipra_subst weightedCount [subst_rationalEq,subst_matTrace,subst_matMul,subst_blockMetric,
  subst_fstT,subst_multiply,subst_natCode,subst_sndT]

theorem weighted_trace_extend {U P Q Z L m : PTm n}
    (upd : Γ ⊢[PRAAx] matEq Q (matAdd P (matMul Z L m h m) m m) m m)
    (act : Γ ⊢[PRAAx] matEq (matMul U Z m m h) (matMul Z W m h h) m h)
    (lz : Γ ⊢[PRAAx] matEq (matMul L Z h m h) (identityMat h) h h) :
    Γ ⊢[PRAAx] matTrace (matMul U Q m m m) m ≐
      add (matTrace (matMul U P m m m) m) (matTrace W h) := by
  have e := matEq_trans (matMul_congr_right U m m m upd) (matMul_add_right _ _ _ _ _ _)
  refine (matTrace_congr_matEq e).eqTrans ((matTrace_add _ _ _).eqTrans (add_congr (.eqRefl _) ?_))
  ipra_mat_trace [act,lz]

theorem advance_weightedCount (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hi : Γ ⊢[PRAAx] lt i v)
    (old : Γ ⊢[PRAAx] good E a A u v h i st)
    (ih : Γ ⊢[PRAAx] weightedCount A W u v h st) :
    Γ ⊢[PRAAx] weightedCount A W u v h (step A u v h i st) := by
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
    have tr := weighted_trace_extend (extend_eq A C (selector v h i) B m k h) act lz
    ipra_rw [sel_zero (eqb_of_ne (Common.ne_of_lt hit))] using [subst_weightedCount]
    unfold weightedCount
    dsimp only
    ipra_rw [fst_pair,snd_pair] using [subst_rationalEq,subst_matTrace,subst_matMul,
      subst_multiply,subst_natCode]
    exact ipra_chain rationalEq_trans [rationalEq_of_eq tr,
      rationalEq_add_congr ih (rationalEq_refl _),rationalEq_of_eq (natural_scale_succ _ _)]
  ipra_rw [sel_one (eqb_of_eq miss)] using [subst_weightedCount]
  exact ih

#print axioms weighted_trace_extend
#print axioms advance_weightedCount

end LeanProofs.IPRA.Analysis.RationalBlockRank
