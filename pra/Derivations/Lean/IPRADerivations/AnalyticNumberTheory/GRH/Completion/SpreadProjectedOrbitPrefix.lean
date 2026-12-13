import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingPositive

/-! Discard the final rows of an arbitrary rectangular Gaussian table. The first rows may be repacked in a different table since only cellwise agreement on the retained rectangle matters. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_sum positiveTerms positive_add)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMatrixCompression (energy rowGram subst_rowGram)
open SpreadPairingPositive (norm_positive)
open SpreadMatrixTrace (tr cyclic diagonal diagonal_at same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadGramError (sub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_positive (A M N i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] positive (cell (rowGram A M N) i i) := by
  refine positive_congr (right_map_cell _ _ _ _ _ _ _ hi hi).eqSymm ?_
  refine positive_sum _ _ _ ?_
  unfold positiveTerms
  ipra_enter [hj] with [hi] using [subst_scalarData,subst_adjoint]
  have a := adjoint_at (Syn.shift A) _ _ _ _ hi hj
  exact positive_congr ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) a)).eqSymm (norm_positive _)

theorem first_rows (A B J K N : PTm n) (hj : Γ ⊢[PRAAx] le J K)
    (e : Γ ⊢[PRAAx] same A B J N) :
    Γ ⊢[PRAAx] tr (rowGram A K N) J ≐ energy B J N := by
  refine Prf.eqTrans ?_ (cyclic (adjoint B J N) B N J).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hj,e] using [subst_rowGram,subst_same]
  simp only [diagonal_at]
  have hk := le_trans hi hj
  refine (right_map_cell _ _ _ _ _ _ _ hk hk).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hi).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hl] with [hi,hk,e] using [subst_scalarData,subst_adjoint,subst_same]
  have f := read e hi hl
  have g := (adjoint_at _ _ _ _ _ hk hl).eqTrans ((point_congr f).eqTrans
    (adjoint_at _ _ _ _ _ hi hl).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr f g).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

private theorem drop_tail (x a b : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub x (qadd a b))) (hb : Γ ⊢[PRAAx] positive b) :
    Γ ⊢[PRAAx] positive (qsub x a) := by
  refine positive_congr ?_ (positive_add _ _ h hb)
  ipra_gauss_eq

theorem prefix_bound (A B J L N x : PTm n)
    (e : Γ ⊢[PRAAx] same A B J N)
    (h : Γ ⊢[PRAAx] positive (qsub x (energy A (J+L) N))) :
    Γ ⊢[PRAAx] positive (qsub x (energy B J N)) := by
  have f := first_rows A B J (J+L) N (by ipra_le!) e
  have s := GaussianRationalMatrixFiniteSums.sum_split diagonal J L (rowGram A (J+L) N) (Γ := Γ)
  have g := (cyclic (adjoint A (J+L) N) A N (J+L) (Γ := Γ)).eqTrans s
  have u := g.eqTrans (qadd_congr f (.eqRefl _))
  refine drop_tail _ _ _ (positive_congr (sub_congr (.eqRefl _) u) h) ?_
  refine positive_sum _ _ _ ?_
  unfold positiveTerms
  ipra_enter [hi] using [subst_rowGram,subst_rightMap,subst_adjoint]
  refine positive_congr (offset_at _ _ _ _).eqSymm ?_
  simp only [diagonal_at]
  exact row_positive _ _ _ _ (by ipra_le sl hi)

#print axioms row_positive
#print axioms first_rows
#print axioms prefix_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
