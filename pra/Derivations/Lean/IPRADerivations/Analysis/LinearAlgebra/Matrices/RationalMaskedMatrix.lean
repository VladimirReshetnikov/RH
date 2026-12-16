import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleRaw
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Core.EvalTactics

/-! # Assigning each matrix to a single label

Column i contains the matrix at label tag(i) and zero matrices elsewhere.
The selected matrix can have arbitrary rational codes as entries. We
normalize scalar terms before applying the single-term sum identity. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra (condVal condVal_one condVal_zero subst_condVal matEq matEqRow cell_congr)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalGreedySubspaceSelection (matSum matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFubini (columnBody column_entry)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalSumSingle (supportedAt sum_single_raw)
open RationalGaussianEmbedding (subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def masked (tag X : PTm 2) : PTm 3 :=
  let s := fstT (var 2)
  let zx := sndT (var 2)
  condVal (eqb (inst2 tag (var 1) (fstT zx)) (var 0))
    (inst2 X (var 1) (sndT zx)) (zeroMat s s)

theorem masked_at (tag X : PTm 2) (j i s z x : PTm n) :
    Γ ⊢[PRAAx] inst3 (masked tag X) j i (pairT s (pairT z x)) ≐
      condVal (eqb (inst2 tag i z) j) (inst2 X i x) (zeroMat s s) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,i,pairT s (pairT z x)] (masked tag X) ≐ _
  simp only [masked,subst_condVal,subst_eqb,subst_inst2,subst_zeroMat,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_condVal,subst_eqb,subst_inst2,subst_zeroMat]

theorem masked_hit (X : PTm 2) (s x : PTm n) {tag : PTm 2} {j i z : PTm n}
    (h : Γ ⊢[PRAAx] inst2 tag i z ≐ j) :
    Γ ⊢[PRAAx] inst3 (masked tag X) j i (pairT s (pairT z x)) ≐ inst2 X i x :=
  (masked_at _ _ _ _ _ _ _).eqTrans (condVal_one (eqb_of_eq h))

theorem masked_miss (X : PTm 2) (s x : PTm n) {tag : PTm 2} {j i z : PTm n}
    (h : Γ ⊢[PRAAx] neg (inst2 tag i z ≐ j)) :
    Γ ⊢[PRAAx] inst3 (masked tag X) j i (pairT s (pairT z x)) ≐ zeroMat s s :=
  (masked_at _ _ _ _ _ _ _).eqTrans (condVal_zero (eqb_of_ne h))

theorem masked_column (X : PTm 2) (s x : PTm n) {tag : PTm 2} {i z J : PTm n}
    (hi : Γ ⊢[PRAAx] lt (inst2 tag i z) J) :
    Γ ⊢[PRAAx] matEq (matSum (columnBody (masked tag X)) J (pairT i (pairT s (pairT z x))) s)
      (inst2 X i x) s s := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [hi] using [subst_matSum,subst_inst2,subst_cell,subst_rationalEq]
  refine rationalEq_trans (rationalEq_of_eq (matSum_at _ _ _ _ _ _ hr hc)) ?_
  refine rationalEq_trans (sum_single_raw _ _ _ _ hi ?_) ?_
  · unfold supportedAt
    ipra_enter [_hj,ne] with [hr,hc] using [subst_inst2,subst_scalarZero]
    refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
    exact (cell_congr ((column_entry _ _ _ _).eqTrans (masked_miss X _ _ (Order.ne_symm ne)))
      (.eqRefl _) (.eqRefl _)).eqTrans (zeroMat_at _ _ _ _ hr hc)
  · apply rationalEq_of_eq
    refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
    exact cell_congr ((column_entry _ _ _ _).eqTrans (masked_hit X _ _ (.eqRefl _)))
      (.eqRefl _) (.eqRefl _)

#print axioms masked_hit
#print axioms masked_miss
#print axioms masked_column

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
