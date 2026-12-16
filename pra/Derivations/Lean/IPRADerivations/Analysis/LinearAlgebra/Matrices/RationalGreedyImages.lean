import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedImages

/-! # Greedy selection preserves a common bound on tested columns -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedyPick greedyPick_in_range
  greedyBasis_succ greedyRank_succ greedyRank_zero subst_greedyRank subst_greedyBasis)
open RationalOrthogonalBasis (positivePivots_zero)
open RationalArgmin (subst_rationalLE)
open RationalPositiveDefiniteInverse (subst_quadForm)
open RationalOrthogonalBasis (subst_colVec)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (absorbBasis absorbRank absorbCols_kernel_complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imageCaps (W : PTm 2) (H T L N m k y a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    columnCap (Syn.shift H) (matMul (Syn.shift T) (inst2 W (var 0) (Syn.shift y))
      (Syn.shift L) (Syn.shift m) (Syn.shift k)) (Syn.shift L) (Syn.shift k) (Syn.shift a))

ipra_subst imageCaps [Syn.shift_subst,Syn.subst_shift]

theorem image_cap_at {W : PTm 2} {H T L N m k y a g : PTm n}
    (h : Γ ⊢[PRAAx] imageCaps W H T L N m k y a)
    (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] columnCap H (matMul T (inst2 W g y) L m k) L k a := by
  ipra_elim h at g with [hg] using [imageCaps,subst_columnCap,subst_matMul,subst_inst2]

theorem cap_empty (H V L a : PTm n) : Γ ⊢[PRAAx] columnCap H V L zero a := by
  unfold columnCap
  ipra_enter [hj] using [subst_rationalLE,subst_quadForm,subst_colVec]
  exact lt_irrefl _ _ (lt_of_lt_of_le hj (zero_le _))

theorem greedy_cap (W : PTm 2) (H T G L N m k y a j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (tests : Γ ⊢[PRAAx] imageCaps W H T L N m k y a) :
    let B := greedyBasis W G N m k y j
    let r := greedyRank W G N m k y j
    Γ ⊢[PRAAx] positivePivots (metricGram G B m r) r ⋏
      columnCap H (matMul T B L m r) L r a := by
  dsimp only
  ipra_binduct j using
    [subst_greedyBasis,subst_greedyRank,subst_matMul,subst_columnCap,subst_metricGram,subst_positivePivots]
  · ipra_rw [greedyRank_zero] using [subst_matMul,subst_columnCap,subst_metricGram,subst_positivePivots]
    exact .andI (positivePivots_zero _) (cap_empty _ _ _ _)
  · ipra_step [ih] with [sym,piv,hN,tests] using
      [subst_symmetric,subst_positivePivots,subst_imageCaps,subst_greedyBasis,
        subst_greedyRank,subst_matMul,subst_columnCap,subst_metricGram]
    ipra_scope i sh Δ shifting [G,N,m,k,y]
    let B := greedyBasis W G' N' m' k' y' i
    let r := greedyRank W G' N' m' k' y' i
    let g := greedyPick W G' B r N' m' k' y'
    have hg : Δ ⊢[PRAAx] lt g N' := greedyPick_in_range W hN
    have eb := greedyBasis_succ (Γ := Δ) W G' N' m' k' y' i
    have er := greedyRank_succ (Γ := Δ) W G' N' m' k' y' i
    dsimp only at eb er
    refine .andI ?_ ?_
    · ipra_rw [eb,er] using [subst_metricGram,subst_positivePivots]
      exact (absorbCols_kernel_complement G' B (inst2 W g y') m' r k' sym piv ih.andE₁).andE₁
    · ipra_rw [eb,er] using [subst_matMul,subst_columnCap]
      exact absorbed_cap G' _ _ B (inst2 W g y') _ m' r k' _ sym piv ih.andE₁ ih.andE₂
        (image_cap_at tests hg)

#print axioms greedy_cap

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
