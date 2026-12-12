import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIsometryPairing

/-! The Frobenius pairing is a positive Hermitian form on Gaussian
rational tables. Conjugation reverses the pairing, so the energy is
fixed by conjugation. The energy is a sum of squared norms of the
entries over the rectangle, hence nonnegative. No hypothesis on the
table is used. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingPositive

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalL1 (raw_den_positive raw_represents nonnegative_of_representation)
open GaussianPositiveRealArithmetic (positive positive_congr positive_embed positive_sum
  positiveTerms)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at conjugate_product)
open SpreadMatrixTrace (tr diagonal diagonal_at trace_eq)
open SpreadProjectionPairing (pairing)
open SpreadMatrixCompression (energy)
open SpreadNeighborPullAdjoint (absorb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_conj (A B M N : PTm n) :
    Γ ⊢[PRAAx] point (pairing A B M N) ≐ pairing B A M N := by
  refine (point_sum diagonal N (rightMap (adjoint A M N) B N M N)).eqTrans ?_
  refine Prf.eqTrans ?_ (trace_eq (absorb (adjoint B M N) A N M N))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_rightMap,subst_adjoint]
  simp only [point_body_at,diagonal_at]
  exact conjugate_product (adjoint (Syn.shift A) _ _) (Syn.shift B) _ _ _ _ _ hj hj

theorem energy_real (A M N : PTm n) :
    Γ ⊢[PRAAx] point (energy A M N) ≐ energy A M N :=
  pairing_conj A A M N

theorem norm_positive (q : PTm n) : Γ ⊢[PRAAx] positive (qmul q (point q)) := by
  have hd := raw_den_positive (Γ := Γ) q
  exact positive_congr (actual_squared_norm q).eqSymm
    (positive_embed _ (nonnegative_of_representation _ _ _ (Common.one_le_mul _ _ hd hd)
      (GaussianRationalMetric.qnormSq_represents _ _ _ hd (raw_represents _))))

theorem column_positive (A M N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] positive (cell (rightMap (adjoint A M N) A N M N) j j) := by
  refine positive_congr (right_map_cell _ _ _ _ _ _ _ hj hj).eqSymm ?_
  refine positive_sum _ _ _ ?_
  unfold positiveTerms
  ipra_enter [hi] with [hj] using [subst_scalarData,subst_adjoint]
  have a := adjoint_at (Syn.shift A) _ _ _ _ hi hj
  exact positive_congr ((scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr a (.eqRefl _)).eqTrans (qmul_commutative _ _))).eqSymm (norm_positive _)

theorem energy_positive (A M N : PTm n) : Γ ⊢[PRAAx] positive (energy A M N) := by
  unfold energy pairing tr
  refine positive_sum _ _ _ ?_
  unfold positiveTerms
  ipra_enter [hj] using [subst_rightMap,subst_adjoint]
  simp only [diagonal_at]
  exact column_positive _ _ _ _ hj

#print axioms pairing_conj
#print axioms energy_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingPositive
