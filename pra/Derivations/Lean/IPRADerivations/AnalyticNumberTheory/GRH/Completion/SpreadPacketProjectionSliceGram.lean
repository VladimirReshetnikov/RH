import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSlice

/-! The Gram projector of a slot restriction is invariant. A change of variable in the Gram sum uses the action at the smaller slot width. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData)
open SpreadPacketAction (invariantRow subst_invariant lift lift_inverse contract_of_inverse)
open SpreadRestriction (image inclusion subst_inclusion)
open SpreadOrthogonalProjector (gram subst_gram adjoint_at subst_adjoint)
open SpreadSplit.RegularFrame (reindex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slice_gram_at (r s : PTm 2) (R D K C z i j : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (a : Γ ⊢[PRAAx] inclusion r s C C z) (b : Γ ⊢[PRAAx] inclusion s r C C z)
    (w : Γ ⊢[PRAAx] SpreadPacketAction.invariant (lift r) R (K*C) (pairT K z))
    (hi : Γ ⊢[PRAAx] lt i (K*C)) (hj : Γ ⊢[PRAAx] lt j (K*C)) :
    let P := gram (slice R D K C) (D*C) (K*C)
    Γ ⊢[PRAAx] cell P (inst2 (lift r) i (pairT K z)) (inst2 (lift r) j (pairT K z)) ≐ cell P i j := by
  intro P
  have u := lift_inverse r s D C z hd a
  have v := lift_inverse r s K C z (le_trans hd h) a
  have x := (image _ _ _ _ _ _ v hi).andE₁
  have y := (image _ _ _ _ _ _ v hj).andE₁
  have t := contract_of_inverse _ _ _ _ u (lift_inverse s r D C z hd b)
  refine Prf.eqSymm ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ x y).eqSymm))
  refine reindex scalarBody scalarBody _ _ _ _ _ _ t ?_
  ipra_enter [hk] with [a,w,u,x,hi,hj,hd,h] using [subst_scalarData,subst_adjoint,subst_slice,
    subst_inclusion,subst_invariant,subst_inst2]
  have k := (image _ _ _ _ _ _ u hk).andE₁
  have l := slice_equivariant _ _ _ _ _ _ _ _ _ hd h a w hk hi
  have m := slice_equivariant _ _ _ _ _ _ _ _ _ hd h a w hk hj
  have e := (adjoint_at _ _ _ _ _ k x).eqTrans
    ((point_congr l).eqTrans (adjoint_at _ _ _ _ _ hk hi).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e.eqSymm m.eqSymm).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem slice_gram (r s : PTm 2) (R D K C z : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (a : Γ ⊢[PRAAx] inclusion r s C C z) (b : Γ ⊢[PRAAx] inclusion s r C C z)
    (w : Γ ⊢[PRAAx] SpreadPacketAction.invariant (lift r) R (K*C) (pairT K z)) :
    Γ ⊢[PRAAx] SpreadPacketAction.invariant (lift r)
      (gram (slice R D K C) (D*C) (K*C)) (K*C) (pairT K z) := by
  unfold SpreadPacketAction.invariant invariantRow
  ipra_enter [hi,hj] with [a,b,w,hd,h] using [subst_inclusion,subst_invariant,subst_cell,subst_gram,subst_slice]
  exact slice_gram_at _ _ _ _ _ _ _ _ _ hd h a b w hi hj

#print axioms slice_gram_at
#print axioms slice_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
