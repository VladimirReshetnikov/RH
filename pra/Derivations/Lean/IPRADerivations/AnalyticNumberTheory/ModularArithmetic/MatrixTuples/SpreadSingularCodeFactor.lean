import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeMove
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation

/-! # The two projections in survivor coordinates

Conjugation on simultaneous ranks uses the convention g⁻¹ i g,
hence the reverse conjugation program on the survivor list. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous renaming permutation → tuplePermutation
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total factorModulus factorRank subst_factorModulus subst_factorRank
   factor_zero factor_lt factor_permutation conjugation conjugation_at permutes_ranks)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)
open SpreadSplit (parameters run reverseConjugate reverse_program)
open SpreadSplit.Bessel (multiplyLeft undoLeft multiply_program undo_left_program)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i g : PTm n}

def groupFactor (side : Bool) (q p d f i : PTm n) :=
  toGroup (factorModulus side q p) d f (factorRank side q p d f i)

ipra_subst groupFactor [subst_toGroup,subst_factorModulus,subst_factorRank]

theorem factor_field (side : Bool) (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] field (factorModulus side q p) d := by
  cases side
  · exact hq
  · exact hp

theorem groupFactor_zero (side : Bool) (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] groupFactor side q p d f zero ≐ zero := by
  unfold groupFactor
  ipra_rw [factor_zero side d f hq.andE₁ hp.andE₁] using [subst_toGroup]
  exact toGroup_zero f (factor_field side hq hp)

theorem groupFactor_lt (side : Bool) (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] lt (groupFactor side q p d f i) (survivors (factorModulus side q p) d f) :=
  (toGroup_read (factor_field side hq hp) (factor_lt side hq.andE₁ hp.andE₁ hi)).andE₁

theorem groupFactor_permutation (side rev : Bool)
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let project := groupFactor side q p d f
    let v := parameters (factorModulus side q p) d f
    Γ ⊢[PRAAx] project (inst2 (tuplePermutation rev) i (pairT g (args q p d f))) ≐
      inst2 (if rev then undoLeft else multiplyLeft) (project i) (pairT (project g) v) := by
  dsimp only [groupFactor]
  ipra_rw [factor_permutation side rev hq.andE₁ hp.andE₁ hg hi] using [subst_toGroup]
  exact toGroup_permutation rev (factor_field side hq hp)
    (factor_lt side hq.andE₁ hp.andE₁ hg) (factor_lt side hq.andE₁ hp.andE₁ hi)

theorem reverse_as_left (y : PTm n) (h : Γ ⊢[PRAAx] field p d)
    (hg : Γ ⊢[PRAAx] lt g (survivors p d f)) (hi : Γ ⊢[PRAAx] lt i (survivors p d f)) :
    let v := parameters p d f
    Γ ⊢[PRAAx] inst2 undoLeft (inst2 multiplyLeft g (pairT i v)) (pairT g v) ≐
      inst2 reverseConjugate i (pairT g (pairT v y)) := by
  have hp := h.andE₁
  have hd := h.andE₂.andE₁
  have u := unit_belongs _ _ f h
  refine (congrInst2 _ (run _ _ _ _ _ _ _ _ (multiply_program _ _ _ _)) (.eqRefl _)).eqTrans
    ((run _ _ _ _ _ _ _ _ (undo_left_program _ _ _ _)).eqTrans ?_)
  refine (transport_combine _ _ _ _ _ _ _ _ h (word_belongs _ _ _ _ h hi) u hg).eqTrans ?_
  refine Prf.eqTrans ?_ (run _ _ _ _ _ _ _ _ (reverse_program _ _ _ _ _)).eqSymm
  exact rank_congr _ _ _ ((product_congr _ _ _ (.eqRefl _) (right_identity _ _ _ _ hp hd u.andE₁)).eqTrans
    (right_identity _ _ _ _ hp hd (product_lt _ _ _ _ _ hp hd)))

theorem groupFactor_conjugation (side : Bool) (y : PTm n)
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let project := groupFactor side q p d f
    let v := parameters (factorModulus side q p) d f
    Γ ⊢[PRAAx] project (inst2 conjugation i (pairT g (args q p d f))) ≐
      inst2 reverseConjugate (project i) (pairT (project g) (pairT v y)) := by
  have bound := range_at _ _ _ _ (permutes_ranks hq.andE₁ hp.andE₁ hi).andE₁ hg
  dsimp only
  ipra_rw [conjugation_at hq.andE₁ hp.andE₁ hg hi] using [subst_groupFactor]
  refine (groupFactor_permutation side true hq hp hg bound).eqTrans ?_
  exact (congrInst2 _ (groupFactor_permutation side false hq hp hi hg) (.eqRefl _)).eqTrans
    (reverse_as_left y (factor_field side hq hp)
      (groupFactor_lt side hq hp hg) (groupFactor_lt side hq hp hi))

#print axioms groupFactor_zero
#print axioms groupFactor_permutation
#print axioms groupFactor_conjugation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
