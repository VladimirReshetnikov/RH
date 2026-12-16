import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAbsorbedClearing

/-! # Local clearing along a greedy sequence of blocks

At most one incoming block is charged per step. The linear map T
can measure costs in a different space from the selection metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedyPick greedyPick_in_range
  greedyBasis_succ greedyRank_succ greedyRank_zero subst_greedyRank subst_greedyBasis)
open RationalOrthogonalBasis (positivePivots_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (absorbBasis absorbRank absorbCols_kernel_complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localBudget (W : PTm 2) (p T L N m k y a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (clearCost (Syn.shift p) (matMul (Syn.shift T) (inst2 W (var 0) (Syn.shift y))
      (Syn.shift L) (Syn.shift m) (Syn.shift k)) (Syn.shift L) (Syn.shift k)) (Syn.shift a))

ipra_subst localBudget [Syn.shift_subst,Syn.subst_shift]

theorem local_at {W : PTm 2} {p T L N m k y a g : PTm n}
    (h : Γ ⊢[PRAAx] localBudget W p T L N m k y a)
    (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] le (clearCost p (matMul T (inst2 W g y) L m k) L k) a := by
  ipra_elim h at g with [hg] using [localBudget,subst_clearCost,subst_matMul,subst_inst2]

theorem greedy_cost (W : PTm 2) (p T G L N m k y a j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (tests : Γ ⊢[PRAAx] localBudget W p T L N m k y a) :
    let B := greedyBasis W G N m k y j
    let r := greedyRank W G N m k y j
    Γ ⊢[PRAAx] positivePivots (metricGram G B m r) r ⋏
      le (clearCost p (matMul T B L m r) L r) (j*a) := by
  dsimp only
  ipra_binduct j using
    [subst_greedyBasis,subst_greedyRank,subst_matMul,subst_clearCost,subst_metricGram,subst_positivePivots]
  · ipra_rw [greedyRank_zero] using [subst_matMul,subst_clearCost,subst_metricGram,subst_positivePivots]
    exact .andI (positivePivots_zero _) (le_congr (cost_empty _ _ _ hp).eqSymm
      (zero_mul _).eqSymm (le_refl _))
  · ipra_step [ih] with [hp,sym,piv,hN,tests] using
      [subst_prime,subst_symmetric,subst_positivePivots,subst_localBudget,subst_greedyBasis,
        subst_greedyRank,subst_matMul,subst_clearCost,subst_metricGram]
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
    · ipra_rw [eb,er,succ_mul] using [subst_matMul,subst_clearCost]
      exact le_trans (absorbed_cost _ _ G' B (inst2 W g y') _ m' r k' hp sym piv ih.andE₁)
        (Common.add_le_add ih.andE₂ (local_at tests hg))

#print axioms greedy_cost

end LeanProofs.IPRA.Analysis.RationalLocalClearing
