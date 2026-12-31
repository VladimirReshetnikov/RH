import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockColumnEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRegularEquality
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.MixedRadix

/-! # Extend a family of columns by regular multiplication

The jth prescribed column is inst2 F j x. Its ith segment of length h
specifies the coordinates of the (i,j) regular block. When the unit is
the first basis element, applying the resulting matrix to eⱼₕ recovers
the entire prescribed column. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open RationalBlockAlgebraDeterminant (isBlockAlgMat unitBlockColumn_coords)
open RationalBlockMatrices (subMat subst_subMat matEq_column_of_blocks sameColumnBlocks)
open RationalBlockSchur (blk subst_blk)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep subst_regRep isRatAlg subst_isRatAlg
  stdCol subst_stdCol subst_inRegAlg inRegAlg_regRep inRegAlg_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a U h i j : PTm n}

private def unitBody (F : PTm 2) : PTm 2 :=
  let E := fstT (fstT (var 1))
  let U := sndT (fstT (var 1))
  let h := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  regRep E h (subMat (inst2 F (rem (var 0) U) x) (quo (var 0) U * h) zero h one)

def fillUnits (F : PTm 2) (E U h x : PTm n) :=
  assemble (unitBody F) U h (pairT (pairT E U) (pairT h x))

ipra_subst fillUnits [subst_assemble,subst_pairT]

private theorem unitBody_at (F : PTm 2) (E U h x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (unitBody F) k (pairT (pairT E U) (pairT h x)) ≐
      regRep E h (subMat (inst2 F (rem k U) x) (quo k U * h) zero h one) := by
  ipra_eval! [unitBody,subst_regRep,subst_subMat,subst_inst2,PTm.subst_mul,quo,rem]

theorem fillUnits_block (F : PTm 2) (E h x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] matEq (blk (fillUnits F E U h x) i j h)
      (regRep E h (subMat (inst2 F j x) (i*h) zero h one)) h h := by
  have qr := div_mod_unique_at (pos_of_lt hj) (.eqRefl (U*i+j)) hj
  refine matEq_congr (.eqRefl _) ((unitBody_at F E U h x (U*i+j)).eqTrans ?_)
    (.eqRefl _) (.eqRefl _) (read (unitBody F) _ h hi hj)
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_regRep,subst_subMat,subst_inst2]

theorem fillUnits_regular (F : PTm 2) (U x : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h (fillUnits F E U h x) := by
  unfold isBlockAlgMat
  ipra_enter [hi,hj] with [alg] using [subst_isRatAlg,subst_inRegAlg,subst_blk,subst_fillUnits]
  ipra_scope [i,j] sh _
  exact inRegAlg_congr_matEq (matEq_symm (fillUnits_block F (sh E) (sh h) (sh x) hi hj))
    (inRegAlg_regRep _ _ _ _ alg)

theorem fillUnits_column (F : PTm 2) (x : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] matEq (matMul (fillUnits F E U h x) (stdCol (U*h) (j*h)) (U*h) (U*h) one)
      (inst2 F j x) (U*h) one := by
  apply matEq_column_of_blocks hh
  unfold sameColumnBlocks
  ipra_enter [hi] with [alg,hh,unit,hj] using [subst_isRatAlg,subst_matEq,subst_stdCol,
    subst_subMat,subst_matMul,subst_fillUnits,subst_inst2]
  ipra_scope i _ _ shifting [E,a,U,h,x]
  have b := fillUnits_block F E' h' x' hi hj
  exact ipra_chain matEq_trans [
    matEq_symm (unitBlockColumn_coords (fillUnits F E' U' h' x') hh unit hi hj),
    matMul_congr_left a' h' h' one b,
    algCoords_regRep E' a' h' _ alg]

#print axioms subst_fillUnits
#print axioms fillUnits_block
#print axioms fillUnits_regular
#print axioms fillUnits_column

end LeanProofs.IPRA.Analysis.RationalGrid
