import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalFirstBlockDeterminant
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots

/-!
# Zero pivot in the original weighted Gram matrix

A zero weighted squared norm forces the weighted conjugate column to vanish
at every original row. The corresponding first Gram row and determinant
therefore vanish.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramZeroPivot

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowGramDiagonal (diagonalValue weighted_gram_diagonal_value normBody norm_body_at
  weighted_square_nonnegative)
open TerminalRowWeightedGram (weightedGram subst_weightedGram weightedAdjoint subst_weightedAdjoint
  weighted_adjoint_at)
open TerminalFirstBlockDeterminant (zeroAfterFirstColumn scalar_det_first_block)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalDeflationError (zeroBody zero_term zero_sum)
open GaussianRationalSyntheticBounds (natCode natCode_represents add_monotone)
open GaussianRationalLinearProduct (scalar_add_zero scalar_zero_add)
open RationalFiniteSum (term subst_term sum subst_sum sum_monotone sum_succ sum_well_formed
  termwiseLE subst_termwiseLE termwise_at)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive reflexive eq_le)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (embed embed_zero rational_equal_of_embed)
open GaussianRationalMetric (qnormSq qnormSq_represents comparison_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalHorner (qzero qmul positive_product)
open GaussianRationalConjugation (point point_congr point_add point_zero point_canonical)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qmul_zero_left qzero_add)
open GaussianTranslatedNonconstant (recode recode_canonical recode_represents)
open GaussianRationalFiniteRoots (canonical_zero_of_represented_norm_zero)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarData subst_scalarData scalarBody scalar_body_at
  sum_zero_of_terms)
open RationalConvexSecants (multiply_natural_representation)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prefix_nonnegative (f : PTm 2) (x b k : PTm n)
    (h : Γ ⊢[PRAAx] termwiseLE zeroBody f b zero x) (hk : Γ ⊢[PRAAx] le k b) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (sum f k x) := by
  have hs := h.shift; have hk' := hk.shift
  refine rationalLE_congr (zero_sum k zero) (.eqRefl _) (sum_monotone zeroBody f k zero x (.allI (.impI ?_)))
  simp [-zero_term, Fm.shift, Syn.shift] at hs hk' ⊢
  exact termwise_at zeroBody f _ zero _ (var 0) hs.wk (lt_of_lt_of_le Prf.hyp0 hk'.wk)

private def termBound (f : PTm 2) (x b r k : PTm n) : Fm PTm n :=
  le k b ⟶ lt r k ⟶ rationalLE (term f r x) (sum f k x)

ipra_subst termBound [subst_le, subst_lt, subst_rationalLE, subst_term, subst_sum]

private theorem nonnegative_term_le_sum (f : PTm 2) (x b r : PTm n)
    (h : Γ ⊢[PRAAx] termwiseLE zeroBody f b zero x)
    (hc : Γ ⊢[PRAAx] wellFormed (term f r x)) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] rationalLE (term f r x) (sum f b x) := by
  have hs := h.shift; have hcs := hc.shift
  have all : Γ ⊢[PRAAx] .all (termBound f (Syn.shift x) (Syn.shift b) (Syn.shift r) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, lt_QF _ _, le_QF _ _⟩) [subst_termBound]
    · exact .impI (.impI (lt_zero_absurd _ Prf.hyp0))
    · refine .impI (.impI ?_)
      simp [Fm.shift, Syn.shift] at hs hcs ⊢
      refine .orE (Order.lt_succ_cases Prf.hyp0) ?_ ?_
      · exact transitive (.impE (.impE Prf.hyp0.wk.wk.wk (le_trans (le_succ_self _) Prf.hyp0.wk.wk)) Prf.hyp0)
          (rationalLE_congr (scalar_add_zero _ (sum_well_formed _ _ _)) (RationalFiniteSum.sum_succ _ _ _).eqSymm
            (add_monotone _ _ _ _ (reflexive _)
              (by rw [← zero_term (var 0 : PTm (n + 1)) zero]
                  exact termwise_at zeroBody f _ zero _ (var 0) hs.wk.wk.wk.wk Prf.hyp0.wk.wk)))
      · exact rationalLE_congr (scalar_zero_add _ hcs.wk.wk.wk.wk) (RationalFiniteSum.sum_succ _ _ _).eqSymm
          (add_monotone _ _ _ _
            (prefix_nonnegative f _ _ (var 0) hs.wk.wk.wk.wk (le_trans (le_succ_self _) Prf.hyp0.wk.wk))
            (rationalLE_congr (.eqRefl _) (congrInst2 f Prf.hyp0 (.eqRefl _)) (reflexive _)))
  exact .impE (.impE (show Γ ⊢[PRAAx] termBound f x b r b by
    ipra_simpa_inst [subst_termBound] using all.allE b) (le_refl b)) hr

private theorem point_recode (z : PTm n) : Γ ⊢[PRAAx] point (recode z) ≐ point z :=
  (point_add qzero z).eqTrans ((qadd_congr point_zero (.eqRefl (point z))).eqTrans (qzero_add _ (point_canonical _)))

private theorem weighted_adjoint_term_zero (t z : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode t) (qnormSq z)) (natCode zero)) :
    Γ ⊢[PRAAx] qmul (naturalPoint t) (point z) ≐ qzero := by
  let a := rawGaussian z
  let E := rawDen z
  let s := ComplexLogarithmRemainder.normSq a
  have hE := raw_den_positive (Γ := Γ) z
  have sq := qnormSq_represents z a E hE (raw_represents z)
  have rep := multiply_natural_representation t (qnormSq z) s (E*E) sq
  have e := comparison_to_cleared _ _ (t*s) zero (E*E) one rep (natCode_represents zero) h
  have p : Γ ⊢[PRAAx] t*s ≐ zero :=
    le_antisymm (le_congr (one_mul _) (zero_mul _) e) (zero_le _)
  refine .orE (zero_or_zero_of_mul p) ?_ ?_
  · have wt : (t ≐ zero) :: Γ ⊢[PRAAx] naturalPoint t ≐ naturalPoint zero := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [Prf.hyp0]
        using [GaussianRationalNaturalScale.subst_naturalPoint]
    exact (qmul_congr (wt.eqTrans natural_point_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)
  · have rz := canonical_zero_of_represented_norm_zero (recode z) a E (recode_canonical z) hE.wk
      (recode_represents z) Prf.hyp0
    have pz := (point_recode z).eqSymm.eqTrans ((point_congr rz).eqTrans point_zero)
    exact (qmul_congr (.eqRefl _) pz).eqTrans (qmul_zero_right _)

private theorem zero_pivot_adjoint_at (w : PTm 2) (A b N x r : PTm n)
    (hN : Γ ⊢[PRAAx] lt zero N) (hr : Γ ⊢[PRAAx] lt r b)
    (hp : Γ ⊢[PRAAx] cell (weightedGram w A b N x) zero zero ≐ qzero) :
    Γ ⊢[PRAAx] cell (weightedAdjoint w A b N x) zero r ≐ qzero := by
  let z := pairT A (pairT x (pairT zero zero))
  have e := (weighted_gram_diagonal_value (Γ := Γ) w A b N x zero hN).eqSymm.eqTrans
    (hp.eqTrans embed_zero.eqSymm)
  have zeroOrder : Γ ⊢[PRAAx] rationalLE (sum (normBody w) b z) (natCode zero) :=
    eq_le (rational_equal_of_embed (diagonalValue w A b x zero) (natCode zero) e)
  have nonnegative : Γ ⊢[PRAAx] termwiseLE zeroBody (normBody w) b zero z := by
    refine .allI (.impI ?_)
    simp [z, Syn.shift]
    exact rationalLE_congr (.eqRefl _) (norm_body_at w _ _ zero (var 0)).eqSymm
      (weighted_square_nonnegative _ _)
  have lower := nonnegative_term_le_sum (normBody w) z b r nonnegative
    (by simpa only [z, RationalFiniteSum.term, subst_wellFormed, Syn.subst_var, Syn.inst_zero] using
          Prf.eqSubst1 (wellFormed (var 0) : Fm PTm (n + 1)) (norm_body_at w A x zero r).eqSymm
            (by simpa only [subst_wellFormed, Syn.subst_var, Syn.inst_zero] using
                  RationalArithmetic.multiply_guard _ _)) hr
  have rz := rationalLE_congr (norm_body_at w A x zero r) (.eqRefl _) (transitive lower zeroOrder)
  exact (weighted_adjoint_at w A b N x hN hr).eqTrans (weighted_adjoint_term_zero _ _ rz)

open GaussianRationalMatrixFiniteSums (zeroTerms)

/-- A zero original weighted pivot forces every entry of its first Gram row to be zero. -/
theorem zero_pivot_first_row_at (w : PTm 2) (A b N x j : PTm n)
    (hN : Γ ⊢[PRAAx] lt zero N) (hj : Γ ⊢[PRAAx] lt j N)
    (hp : Γ ⊢[PRAAx] cell (weightedGram w A b N x) zero zero ≐ qzero) :
    Γ ⊢[PRAAx] cell (weightedGram w A b N x) zero j ≐ qzero := by
  let H := weightedAdjoint w A b N x
  have hN' := hN.shift; have hp' := hp.shift
  refine (right_map_cell H A N b N zero j hN hj).eqTrans ?_
  refine sum_zero_of_terms scalarBody b (scalarData H A zero j) (.allI (.impI ?_))
  simp [H, Fm.shift, Syn.shift] at hN' hp' ⊢
  exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
    ((qmul_congr (zero_pivot_adjoint_at w _ _ _ _ (var 0) hN'.wk Prf.hyp0 hp'.wk) (.eqRefl _)).eqTrans
      (qmul_zero_left _))

/-- A zero pivot of the original weighted Gram matrix forces its determinant to vanish. -/
theorem zero_pivot_determinant (w : PTm 2) (A b k x : PTm n)
    (hp : Γ ⊢[PRAAx] cell (weightedGram w A b (succ k) x) zero zero ≐ qzero) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w A b (succ k) x) (succ k) ≐ qzero := by
  let G := weightedGram w A b (succ k) x
  have hp' := hp.shift
  have h : Γ ⊢[PRAAx] zeroAfterFirstColumn G k zero := by
    refine .allI (.impI ?_)
    simp [G, Fm.shift, Syn.shift] at hp' ⊢
    exact zero_pivot_first_row_at w _ _ _ _ (succ (var 0))
      (Order.lt_succ_of_le (zero_le _)) (Order.lt_succ_of_le Prf.hyp0) hp'.wk
  exact (scalar_det_first_block G k h).eqTrans ((qmul_congr hp (.eqRefl _)).eqTrans (qmul_zero_left _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramZeroPivot
