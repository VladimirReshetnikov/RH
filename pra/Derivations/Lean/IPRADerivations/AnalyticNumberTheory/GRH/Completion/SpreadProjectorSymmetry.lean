import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorDual

/-! The adjoint of the projector has all its columns in the original
frame. Hence P P* = P*. Taking adjoints gives P = P*, without asking
for a symmetry certificate on the computed Gram inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point point_congr point_involution_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianScalarDeterminantFullRank (leftInverse subst_leftInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cross (A B M N K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] point (cell (rightMap A (adjoint B K N) M N K) i j) ≐
      cell (rightMap B (adjoint A M N) K N M) j i := by
  refine (conjugate_product A (adjoint B K N) M N K i j hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hj hi).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hj hi).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hj] using [subst_scalarData,subst_adjoint]
  have e := (adjoint_at (adjoint (Syn.shift B) _ _) _ _ _ _ ht hj).eqTrans
    ((point_congr (adjoint_at _ _ _ _ _ hj ht)).eqTrans (involution _))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    ((qmul_recode_left _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

private def factor (A M N : PTm n) :=
  adjoint (rightMap A (leftInverse (gram A M N) N) M N N) M N

ipra_subst factor

private theorem reflected (A M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (adjoint (projector A M N) M M) i j ≐
      cell (rightMap A (factor A M N) M N M) i j := by
  let L := leftInverse (gram A M N) N
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (right_map_assoc_at A L (adjoint A M N) M N N M j i hj hi).eqSymm).eqTrans
      (cross _ _ _ _ _ _ _ hj hi))

theorem fixes_adjoint (A M N i j : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    let P := projector A M N
    Γ ⊢[PRAAx] cell (rightMap P (adjoint P M M) M M M) i j ≐ point (cell P j i) := by
  intro P
  refine (right_map_cell P _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((right_map_cell P (rightMap A (factor A M N) M N M) M M M i j hi hj).eqSymm.eqTrans
      ((fixes A (factor A M N) M N M i j hA ha hi hj).eqTrans
        ((reflected A M N i j hi hj).eqSymm.eqTrans (adjoint_at _ _ _ _ _ hj hi)))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hj] using [P,subst_scalarData,subst_adjoint,subst_projector,subst_factor,subst_rightMap]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (reflected (Syn.shift A) _ (Syn.shift N) _ _ ht hj)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)

theorem symmetric (A M N i j : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    let P := projector A M N
    Γ ⊢[PRAAx] point (cell P i j) ≐ cell P j i := by
  intro P
  exact (fixes_adjoint A M N j i hA ha hj hi).eqSymm.eqTrans
    ((cross P P M M M i j hi hj).eqSymm.eqTrans
      ((point_congr (fixes_adjoint A M N i j hA ha hi hj)).eqTrans
        (point_involution_canonical _ (product_canonical A (dual A M N) M N M j i hj hi))))

#print axioms symmetric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector
