import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameSpan

/-! A self-adjoint projection that fixes the translates of
its columns by a permutation and its inverse commutes
with that permutation. Compare the two matrix products
by changing the summation index. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPermutationSum (range_at inverse_at)
open SpreadOrthogonalProjector (projector subst_projector adjoint subst_adjoint adjoint_at dual subst_dual)
open SpreadMatrixTrace (same subst_same row subst_row read chain flip post pre assoc star reverse_product)
open SpreadProjectionPairing (orthogonal of_frame)
open GaussianRationalConjugation (point_congr)
open GaussianRationalMatrixFiniteSums (scalarBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

theorem undo_entry (f g : PTm 2) (P M z i j : PTm n)
    (h : Γ ⊢[PRAAx] contract f g M z) (s : Γ ⊢[PRAAx] same (adjoint P M M) P M M)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (adjoint (move g P M M z) M M) i (inst2 f j z) ≐ cell P i j := by
  have b := range_at _ _ _ _ h.andE₁ hj
  have e := inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₁ hj
  have c := move_at g P M M z _ i b hi
  ipra_rw [e] at c using [subst_cell]
  exact (adjoint_at _ _ _ _ _ b hi).eqTrans ((point_congr c).eqTrans
    ((adjoint_at _ _ _ _ _ hj hi).eqSymm.eqTrans (read s hi hj)))

theorem exchange (f g : PTm 2) (P M z : PTm n)
    (h : Γ ⊢[PRAAx] contract f g M z) (s : Γ ⊢[PRAAx] same (adjoint P M M) P M M) :
    Γ ⊢[PRAAx] same (rightMap P (move f P M M z) M M M)
      (rightMap (adjoint (move g P M M z) M M) P M M M) M M := by
  unfold same row
  ipra_enter [hi,hj] with [h,s] using [subst_cell,subst_rightMap,subst_adjoint,subst_move,
    subst_same,subst_contract]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine reindex scalarBody scalarBody f g _ _ _ _ h ?_
  ipra_enter [ht] with [h,s,hi,hj] using [subst_scalarData,subst_adjoint,subst_move,
    subst_same,subst_contract]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (undo_entry f g _ _ _ _ _ h s hi ht).eqSymm (move_at f _ _ _ _ _ _ ht hj)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)

theorem commute (f g : PTm 2) (P M z : PTm n)
    (h : Γ ⊢[PRAAx] contract f g M z) (s : Γ ⊢[PRAAx] same (adjoint P M M) P M M)
    (hf : Γ ⊢[PRAAx] stable f P P M M z) (hg : Γ ⊢[PRAAx] stable g P P M M z) :
    Γ ⊢[PRAAx] same (move f P M M z) (adjoint (move g P M M z) M M) M M := by
  let B := move g P M M z
  have e := chain (reverse_product P B M M M) (pre (adjoint B M M) M s)
  exact chain (flip hf) (chain (exchange f g P M z h s) (chain (flip e) (star hg)))

theorem invariant (f g : PTm 2) (P M z i j : PTm n)
    (h : Γ ⊢[PRAAx] contract f g M z) (s : Γ ⊢[PRAAx] same (adjoint P M M) P M M)
    (hf : Γ ⊢[PRAAx] stable f P P M M z) (hg : Γ ⊢[PRAAx] stable g P P M M z)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell P (inst2 f i z) (inst2 f j z) ≐ cell P i j := by
  have b := range_at _ _ _ _ h.andE₁ hj
  exact (move_at _ _ _ _ _ _ _ hi b).eqSymm.eqTrans
    ((read (commute f g P M z h s hf hg) hi b).eqTrans (undo_entry _ _ _ _ _ _ _ h s hi hj))

#print axioms exchange
#print axioms commute
#print axioms invariant

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
