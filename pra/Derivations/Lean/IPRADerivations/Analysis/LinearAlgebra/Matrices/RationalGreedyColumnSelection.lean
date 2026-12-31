import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyFullRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Recovering the input column selected by greedy block absorption

The first step that adds column `j` determines both the chosen block
and the index recorded by absorption within that block. A later step
leaves this address fixed, including when its gain is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalIndependentColumns (greedy_pivots column_mul)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbIdx subst_absorbIdx absorbIdxMatch_at
  absorbCols_kernel_complement colVec subst_colVec colVec_congr_matEq colVec_eq_subMat_colVec)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (W : PTm 2) (G N m k y t j : PTm n)

private def stageStep (W : PTm 2) : PTm 3 :=
  let r := inst2 (greedyRankBody W) (var 0) (sndT (var 2))
  condVal (isLt (fstT (var 2)) r) (var 1) (var 0)

/-- The step at which an occupied slot was added, counting from zero. -/
def greedyStage :=
  ap2 (rec2 zero (stageStep W)) t (pairT j (greedyParam G N m k y))

ipra_subst greedyStage [subst_greedyParam]

private theorem stage_succ :
    Γ ⊢[PRAAx] greedyStage W G N m k y (succ t) j ≐
      condVal (isLt j (greedyRank W G N m k y t)) (greedyStage W G N m k y t j) t := by
  refine (rec2_succ zero (stageStep W) t (pairT j (greedyParam G N m k y))).eqTrans ?_
  simp only [stageStep,subst_condVal,subst_isLt,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  exact condVal_congr (isLt_congr (fst_pair _ _) ((congrInst2 _ (.eqRefl t) (snd_pair _ _)).eqTrans
    (inst2_greedyRankBody W G N m k y t))) (.eqRefl _) (.eqRefl t)

/-- The block selected at step `t`. -/
def greedyBlockAt :=
  greedyPick W G (greedyBasis W G N m k y t) (greedyRank W G N m k y t) N m k y

/-- The source slot within the block selected at step `t`, for a new column `j`. -/
def greedySlotAt :=
  let V := greedyBasis W G N m k y t
  let r := greedyRank W G N m k y t
  let g := greedyBlockAt W G N m k y t
  cell (absorbIdx G V (inst2 W g y) m r k) zero (monus j r)

ipra_subst greedyBlockAt [subst_greedyPick,subst_greedyBasis,subst_greedyRank]
ipra_subst greedySlotAt [subst_cell,subst_absorbIdx,subst_greedyBasis,subst_inst2,subst_greedyRank]

def greedyBlockIndex :=
  greedyBlockAt W G N m k y (greedyStage W G N m k y t j)

def greedySourceIndex :=
  greedySlotAt W G N m k y (greedyStage W G N m k y t j) j

ipra_subst [greedyBlockIndex,greedySourceIndex]

private def comesFrom (B i : PTm n) :=
  let g := greedyBlockAt W G N m k y i
  let p := greedySlotAt W G N m k y i j
  lt i t ⋏ lt g N ⋏ lt p k ⋏ matEq (colVec B m j) (colVec (inst2 W g y) m p) m one

ipra_subst comesFrom [subst_matEq,subst_colVec,subst_inst2]

private theorem comesFrom_step
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (ih : Γ ⊢[PRAAx] lt j (greedyRank W G N m k y t) ⟶
      comesFrom W G N m k y t j (greedyBasis W G N m k y t) (greedyStage W G N m k y t j))
    (hj : Γ ⊢[PRAAx] lt j (greedyRank W G N m k y (succ t))) :
    Γ ⊢[PRAAx] comesFrom W G N m k y (succ t) j
      (greedyBasis W G N m k y (succ t)) (greedyStage W G N m k y (succ t) j) := by
  let V := greedyBasis W G N m k y t
  let r := greedyRank W G N m k y t
  let g := greedyBlockAt W G N m k y t
  have hg : Γ ⊢[PRAAx] lt g N := greedyPick_in_range W hN
  have h := absorbCols_kernel_complement G V (inst2 W g y) m r k sym piv
    (greedy_pivots W G N m k y t sym piv)
  dsimp only at h
  ipra_rcases h as ⟨_,_,size,pre,_,_,_,_,_,_,_,pick⟩
  have eb := greedyBasis_succ (Γ := Γ) W G N m k y t
  have er := greedyRank_succ (Γ := Γ) W G N m k y t
  dsimp only at eb er
  have limit := lt_congr (.eqRefl _) (er.eqTrans size) hj
  ipra_rw [eb,stage_succ] using [subst_comesFrom]
  ipra_rcases lt_or_le j r as old | fresh with *
  · ipra_rw [condVal_one (isLt_of_lt old)] using [subst_comesFrom]
    have keep := ih.impE old
    unfold comesFrom at keep
    ipra_rcases keep as ⟨hi,hb,hp,col⟩
    exact .andI (Common.lt_succ_of_le (le_of_lt hi)) (.andI hb (.andI hp
      (matEq_trans (colVec_eq_subMat_colVec pre old) col)))
  · ipra_rw [condVal_zero (isLt_of_le fresh)] using [subst_comesFrom]
    have sel := absorbIdxMatch_at pick (Order.monus_lt_of_le_of_lt_add fresh limit)
    have eq := sel.andE₂
    ipra_rw [(eq_add_of_le fresh).eqSymm] at eq using [subst_matEq,subst_colVec]
    exact .andI (le_refl _) (.andI hg (.andI sel.andE₁ eq))

theorem greedy_column
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j (greedyRank W G N m k y t)) :
    let g := greedyBlockIndex W G N m k y t j
    let p := greedySourceIndex W G N m k y t j
    Γ ⊢[PRAAx] lt (greedyStage W G N m k y t j) t ⋏ lt g N ⋏ lt p k ⋏
      matEq (colVec (greedyBasis W G N m k y t) m j) (colVec (inst2 W g y) m p) m one := by
  suffices Γ ⊢[PRAAx] lt j (greedyRank W G N m k y t) ⟶
      comesFrom W G N m k y t j (greedyBasis W G N m k y t) (greedyStage W G N m k y t j)
    from this.impE hj
  ipra_binduct t using [subst_greedyRank,subst_comesFrom,subst_greedyBasis,subst_greedyStage]
  · refine .impI ?_
    exact le_lt_absurd _ (le_congr (greedyRank_zero W G N m k y).eqSymm (.eqRefl j) (zero_le j)) Prf.hyp0
  · ipra_step [ih] with [sym,piv,hN] using [subst_symmetric,subst_positivePivots,
      subst_greedyRank,subst_comesFrom,subst_greedyBasis,subst_greedyStage]
    exact .impI (comesFrom_step W _ _ _ _ _ _ _ sym.wk piv.wk hN.wk ih.wk Prf.hyp0)

/-- The selected block and source determine the translated column itself. -/
theorem greedy_translated_column (U : PTm 2) (G H P N m k y t j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (greedyRank (translateBlockBody U) G N m k
      (greedy199Param G H P m k y) t)) :
    let W := translateBlockBody U
    let x := greedy199Param G H P m k y
    let B := greedyBasis W G N m k x t
    let g := greedyBlockIndex W G N m k x t j
    let p := greedySourceIndex W G N m k x t j
    Γ ⊢[PRAAx] lt g N ⋏ lt p k ⋏ matEq (colVec B m j)
      (matMul (inst2 U g y) (colVec P m p) m m one) m one := by
  intro W x B g p
  have h := greedy_column W G N m k x t j sym piv hN hj
  dsimp only at h
  ipra_rcases h as ⟨_,hg,hp,eq⟩
  have block := inst2_translateBlockBody (Γ := Γ) U g G H P m k y
  refine .andI hg (.andI hp (matEq_trans eq ?_))
  exact matEq_trans (colVec_congr_matEq (matEq_of_eq block) hp)
    (matEq_symm (column_mul (inst2 U g y) P m m k p hp))

/-- A selected column of a measured orbit is the measurement of a
single translate applied to a single column of the input matrix. -/
theorem greedy_measured_column (U : PTm 2) (G H P A L N m k y t j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (greedyRank (translateBlockBody U) G N m k
      (greedy199Param G H P m k y) t)) :
    let W := translateBlockBody U
    let x := greedy199Param G H P m k y
    let B := greedyBasis W G N m k x t
    let r := greedyRank W G N m k x t
    let g := greedyBlockIndex W G N m k x t j
    let p := greedySourceIndex W G N m k x t j
    Γ ⊢[PRAAx] lt g N ⋏ lt p k ⋏ matEq (colVec (matMul A B L m r) L j)
      (matMul A (matMul (inst2 U g y) (colVec P m p) m m one) L m one) L one := by
  intro W x B r g p
  have h := greedy_translated_column U G H P N m k y t j sym piv hN hj
  dsimp only at h
  ipra_rcases h as ⟨hg,hp,eq⟩
  exact .andI hg (.andI hp (matEq_trans (matEq_symm (column_mul A B L m r j hj))
    (matMul_congr_right A L m one eq)))

#print axioms subst_greedyStage
#print axioms subst_greedyBlockAt
#print axioms subst_greedySlotAt
#print axioms subst_greedyBlockIndex
#print axioms subst_greedySourceIndex
#print axioms subst_comesFrom
#print axioms greedy_column
#print axioms greedy_translated_column
#print axioms greedy_measured_column

end LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
