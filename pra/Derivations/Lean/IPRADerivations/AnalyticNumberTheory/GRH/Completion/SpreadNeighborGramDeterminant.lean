import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyDiscriminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowWeightedCauchyBinet

/-! Nonnegativity of the reference determinant from a rectangular
Gram presentation. Grouped Cauchy–Binet contributes a nonnegative
weighted norm on each increasing word, and zero elsewhere. Neither
independence nor a positive lower bound on the row count is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarDeterminant (scalarDet subst_scalarDet constantTable)
open GaussianScalarRectangularDeterminant (orderedData subst_orderedData determinant_ordered_sum orderedBody)
open GaussianPositiveRealArithmetic (positive positive_zero positive_one positive_congr
  positive_from_representation positive_sum subst_positive)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianRationalHorner (qzero qmul qmul_canonical positive_product)
open GaussianRationalConjugation (point point_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiniteSum (sum_index_congr)
open TerminalRowWeightedGram (weightedAdjoint weightedGram weighted_adjoint_at
  subst_weightedAdjoint weighted_gram_ordered_sum)
open TerminalRowCauchyBinet (groupedBody grouped_body_skipped grouped_body_kept rectangular_cauchy_binet)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram)
open SpreadMatrixTrace (same post)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square (c q : PTm n) :
    Γ ⊢[PRAAx] positive (qmul (naturalPoint c) (qmul (point q) q)) := by
  have h := raw_den_positive (Γ := Γ) q
  exact positive_from_representation _ _ _ (qmul_canonical _ _) (positive_product _ _ h h)
    (TerminalRowWeightedFiber.weighted_norm_represents c q (rawGaussian q) (rawDen q) h (raw_represents q))

theorem minor (w : PTm 2) (A b N x u : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] positive (inst2 groupedBody u (orderedData (weightedAdjoint w A b N x) A b N)) := by
  let B := weightedAdjoint w A b N x
  ipra_rcases TerminalRowIncreasing.increasing_rows_bit_cases (TerminalRowMultiplicity.digitRows b N u) N as h | h with [hb]
  · exact positive_congr (grouped_body_skipped B A b N u h).eqSymm positive_zero
  · have a := TerminalRowSignedFiber.ordered_fiber_sum_eq B A b N u hb
    exact positive_congr ((grouped_body_kept B A b N u h).eqTrans
      (a.eqSymm.eqTrans (TerminalRowWeightedFiber.weighted_fiber_sum_eq w A b N u x hb))).eqSymm
      (square _ _)

theorem weighted (w : PTm 2) (A b N x : PTm n) :
    Γ ⊢[PRAAx] positive (scalarDet (weightedGram w A b N x) N) := by
  let B := weightedAdjoint w A b N x
  ipra_rcases zero_or_succ N as h | hn
  · ipra_rw [h] using [subst_scalarDet,TerminalRowWeightedGram.subst_weightedGram]
    exact positive_congr (GaussianPolynomialDeterminant.empty_evaluation
      (constantTable _ zero) zero qzero).eqSymm positive_one
  · refine positive_congr (weighted_gram_ordered_sum w A b N x).eqSymm ?_
    ipra_rcases zero_or_succ b as h | h with [hn]
    · have z := (congrAp2 powF hn h).eqTrans ((pw_succ zero (pred N)).eqTrans (mul_zero _))
      exact positive_congr ((sum_index_congr orderedBody z (.eqRefl (orderedData B A b N))).eqTrans
        (GaussianRationalFiniteSum.sum_zero _ _)).eqSymm positive_zero
    · have hb := le_congr (.eqRefl _) h.eqSymm (Common.one_le_succ (pred b))
      refine positive_congr ((determinant_ordered_sum B A b N).eqSymm.eqTrans
        (rectangular_cauchy_binet B A b N hb)).eqSymm ?_
      apply positive_sum
      unfold B
      ipra_enter [_hi] with [hb] using [subst_positive,subst_orderedData,subst_weightedAdjoint]
      exact minor w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0) hb

private theorem unit_point (q : PTm n) : Γ ⊢[PRAAx] qmul (naturalPoint one) (point q) ≐ point q :=
  (qmul_congr natural_point_one (.eqRefl (point q))).eqTrans
    ((GaussianRationalFiniteProduct.raw_one_left _).eqTrans (recode_eq _ (point_canonical _)))

theorem unit_adjoint (A b N : PTm n) :
    Γ ⊢[PRAAx] same (weightedAdjoint one A b N zero) (adjoint A b N) N b := by
  ipra_enter [hi,hj] using [subst_cell,subst_weightedAdjoint,subst_adjoint]
  refine (weighted_adjoint_at one _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (adjoint_at _ _ _ _ _ hj hi).eqSymm)
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  exact unit_point _

theorem determinant (A b N : PTm n) : Γ ⊢[PRAAx] positive (scalarDet (gram A b N) N) :=
  positive_congr (SpreadNeighborDeterminantPull.congr (post A N (unit_adjoint A b N)))
    (weighted one A b N zero)

#print axioms determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramDeterminant
