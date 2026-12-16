import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCancellation

/-! The adjoint of a pulled back form is the pull back of the adjoint.
A double adjoint recodes each entry, and a product absorbs that
recoding in its right factor. Hence a self-adjoint form remains
self-adjoint after a change of coordinates, and every form isometric
to a self-adjoint form is self-adjoint. No hypothesis on the map is
used. The adjoint and the pulled back form are tables of the expected
shape for every input. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPullAdjoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap right_map_shape)
open GaussianRationalRowElimination (shape)
open GaussianRationalFiberVandermonde (table_length table_row_length)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at involution)
open SpreadMatrixTrace (same subst_same pre post chain flip reverse_product assoc star)
open SpreadNeighborTraceForm (pull subst_pull)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem double_adjoint_at (X M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (adjoint (adjoint X M N) N M) i j ≐ recode (cell X i j) :=
  (adjoint_at (adjoint X M N) N M j i hj hi).eqTrans
    ((point_congr (adjoint_at X M N i j hi hj)).eqTrans (involution _))

theorem absorb (A X K M N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap A (adjoint (adjoint X M N) N M) K M N) (rightMap A X K M N) K N := by
  unfold same
  ipra_enter [hi] using [subst_rightMap,subst_adjoint]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi] using [subst_rightMap,subst_adjoint]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hj] using [subst_rightMap,subst_adjoint,subst_scalarData]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact (qmul_congr (.eqRefl _) (double_adjoint_at _ _ _ _ _ hk hj)).eqTrans
    (qmul_recode_right _ _)

theorem pull_adjoint (T X N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (pull T X N) N N) (pull (adjoint T N N) X N) N N := by
  let U := adjoint X N N
  let S := adjoint T N N
  refine chain (reverse_product U (rightMap T X N N N) N N N) ?_
  refine chain (post (adjoint U N N) N (reverse_product T X N N N)) ?_
  exact chain (absorb (rightMap U S N N N) X N N N) (assoc U S X N N N N)

theorem self_adjoint_pull {T : PTm n} (X : PTm n) {N : PTm n}
    (h : Γ ⊢[PRAAx] same (adjoint T N N) T N N) :
    Γ ⊢[PRAAx] same (adjoint (pull T X N) N N) (pull T X N) N N :=
  chain (pull_adjoint T X N) (pre (adjoint X N N) N (post X N h))

theorem self_adjoint_of_pull {T X S N : PTm n}
    (h : Γ ⊢[PRAAx] same (adjoint T N N) T N N)
    (e : Γ ⊢[PRAAx] same (pull T X N) S N N) :
    Γ ⊢[PRAAx] same (adjoint S N N) S N N :=
  chain (flip (star e)) (chain (self_adjoint_pull X h) e)

theorem adjoint_shape (A M N : PTm n) : Γ ⊢[PRAAx] shape (adjoint A M N) N M := by
  unfold shape adjoint TerminalRowWeightedGram.weightedAdjoint
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hi]
  exact table_row_length _ _ _ _ (var 0) hi

theorem pull_shape (T X N : PTm n) : Γ ⊢[PRAAx] shape (pull T X N) N N :=
  right_map_shape _ _ _ _ _

#print axioms pull_adjoint
#print axioms self_adjoint_of_pull
#print axioms adjoint_shape

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPullAdjoint
