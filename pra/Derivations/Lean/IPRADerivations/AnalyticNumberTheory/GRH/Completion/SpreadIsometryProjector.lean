import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIsometryPairing

/-! The trace is invariant under similarity: tr(F T Q) = tr T when
Q F = 1, for rectangular Q and F. By cyclicity the identity can be
placed on the left, where it recodes each diagonal entry, and a sum
of recoded entries is the original sum. Consequently a change of
coordinates X with X X* = 1 preserves the trace of a form, carries
orthogonal projectors to orthogonal projectors, and preserves the
dimension of the projector of a full column frame. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadIsometryProjector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint projector)
open SpreadMatrixTrace (tr diagonal diagonal_at same chain pre post flip trace_eq assoc cyclic
  dimension)
open SpreadProjectionPairing (orthogonal of_frame)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadIsometryPairing (restored)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_similar {Q F N K : PTm n}
    (h : Γ ⊢[PRAAx] identityCells (rightMap Q F N K N) N) (T : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap (rightMap F T K N N) Q K N K) K ≐ tr T N := by
  refine (cyclic (rightMap F T K N N) Q K N).eqTrans ?_
  refine Prf.eqTrans ?_ (GaussianRationalPermutationSum.sum_recode diagonal N T)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_rightMap,subst_identityCells]
  simp only [diagonal_at]
  exact left_inverse_map_at _ _ _ _ _ _ _ _ h hi hi

theorem trace_pull (T X N : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap X (adjoint X N N) N N N) N) :
    Γ ⊢[PRAAx] tr (pull T X N) N ≐ tr T N :=
  (trace_eq (flip (assoc (adjoint X N N) T X N N N N))).eqTrans (trace_similar h T)

theorem orthogonal_pull {P X N : PTm n} (hp : Γ ⊢[PRAAx] orthogonal P N)
    (h : Γ ⊢[PRAAx] identityCells (rightMap X (adjoint X N N) N N N) N) :
    Γ ⊢[PRAAx] orthogonal (pull P X N) N := by
  let W := adjoint X N N
  let Y := rightMap P X N N N
  have a := assoc (Γ := Γ) W Y (rightMap W Y N N N) N N N N
  have b := assoc (Γ := Γ) P X (rightMap W Y N N N) N N N N
  have c := restored h P Y N N
  have d := chain (flip (assoc (Γ := Γ) P P X N N N N)) (post X N hp.andE₂)
  exact .andI (self_adjoint_pull X hp.andE₁) (chain a (pre W N (chain b (chain c d))))

theorem frame_pull (A X M k : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M k) (ha : Γ ⊢[PRAAx] rank A M k ≐ k)
    (h : Γ ⊢[PRAAx] identityCells (rightMap X (adjoint X M M) M M M) M) :
    Γ ⊢[PRAAx] orthogonal (pull (projector A M k) X M) M ⋏
      (tr (pull (projector A M k) X M) M ≐ naturalPoint k) :=
  .andI (orthogonal_pull (of_frame A M k hA ha) h)
    ((trace_pull _ X M h).eqTrans (dimension A M k hA ha))

#print axioms trace_similar
#print axioms orthogonal_pull
#print axioms frame_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadIsometryProjector
