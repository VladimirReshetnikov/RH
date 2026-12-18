import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyFullRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyImages

/-! # The greedy basis inherits the column mass bound of its blocks -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open RationalArgmin (subst_rationalLE)
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedyPick greedyPick_in_range
  greedyBasis_succ greedyRank_succ greedyRank_zero subst_greedyRank subst_greedyBasis)
open RationalIndependentColumns (greedy_pivots)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blocks (W : PTm 2) (N m k y a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    bounded (inst2 W (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift k) (Syn.shift a))

ipra_subst blocks [Syn.shift_subst,Syn.subst_shift]

theorem block_at {W : PTm 2} {N m k y a g : PTm n}
    (h : Γ ⊢[PRAAx] blocks W N m k y a) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] bounded (inst2 W g y) m k a := by
  ipra_elim h at g with [hg] using [blocks,subst_bounded,subst_inst2]

theorem greedy {W : PTm 2} {G N m k y a : PTm n} (j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (tests : Γ ⊢[PRAAx] blocks W N m k y a) :
    Γ ⊢[PRAAx] bounded (greedyBasis W G N m k y j) m (greedyRank W G N m k y j) a := by
  ipra_binduct j using [subst_greedyBasis,subst_greedyRank,subst_bounded]
  · ipra_rw [greedyRank_zero] using [subst_bounded]
    unfold bounded
    ipra_enter [hj] using [subst_rationalLE,subst_mass]
    exact lt_irrefl _ _ (lt_of_lt_of_le hj (zero_le _))
  · ipra_step [ih] with [sym,piv,hN,tests] using [subst_symmetric,subst_positivePivots,
      subst_blocks,subst_greedyBasis,subst_greedyRank,subst_bounded]
    ipra_scope i sh Δ shifting [G,N,m,k,y]
    let B := greedyBasis W G' N' m' k' y' i
    let r := greedyRank W G' N' m' k' y' i
    let g := greedyPick W G' B r N' m' k' y'
    have hg : Δ ⊢[PRAAx] lt g N' := greedyPick_in_range W hN
    have eb := greedyBasis_succ (Γ := Δ) W G' N' m' k' y' i
    have er := greedyRank_succ (Γ := Δ) W G' N' m' k' y' i
    dsimp only at eb er
    ipra_rw [eb,er] using [subst_bounded]
    exact absorb sym piv (greedy_pivots W G' N' m' k' y' i sym piv) ih (block_at tests hg)

#print axioms block_at
#print axioms greedy

end LeanProofs.IPRA.Analysis.RationalColumnMass
