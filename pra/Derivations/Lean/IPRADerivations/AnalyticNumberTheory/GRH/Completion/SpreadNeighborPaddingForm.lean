import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddingInverse

/-! Pulling a split form back along a padded map acts on the
leading block by the original map. The last square of the form is
unchanged when its entries are canonical. -/

set_option autoImplicit false
set_option maxHeartbeats 295000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianVandermondeCompletionElimination (delta_symm)
open GaussianRationalConjugation (point point_congr point_one point_zero)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_congr recode_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData deltaBody delta_body_at sum_delta)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X T A M N i j : PTm n}

theorem star (h : Γ ⊢[PRAAx] le M N) (b : Γ ⊢[PRAAx] block X A M N) :
    Γ ⊢[PRAAx] block (adjoint X N N) (adjoint A M M) M N := by
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] with [h,b] using [subst_block,subst_adjoint,subst_cell]
    exact (adjoint_at _ _ _ _ _ (le_trans hj h) (le_trans hi h)).eqTrans
      ((point_congr (SpreadMatrixTrace.read b.andE₁ hj hi)).eqTrans
        (adjoint_at _ _ _ _ _ hj hi).eqSymm)
  · ipra_enter [hi,hj,e] with [h,b] using [subst_block,subst_adjoint,subst_mixed]
    have z := mixed_at b hi hj e
    have a := le_trans hi h
    exact .andI ((adjoint_at _ _ _ _ _ hj a).eqTrans ((point_congr z.andE₂).eqTrans point_zero))
      ((adjoint_at _ _ _ _ _ a hj).eqTrans ((point_congr z.andE₁).eqTrans point_zero))

theorem pull_block (X : PTm n) (h : Γ ⊢[PRAAx] le M N) (b : Γ ⊢[PRAAx] block T A M N) :
    Γ ⊢[PRAAx] block (pull T (pad X M N) N) (pull A X M) M N :=
  product h (star h (pad_block X h)) (product h b (pad_block X h))

private theorem point_delta (i j : PTm n) :
    Γ ⊢[PRAAx] point (delta i j) ≐ delta i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · have a := delta_equal i j (Prf.hyp0 : (i ≐ j) :: Γ ⊢[PRAAx] i ≐ j)
    exact (point_congr a).eqTrans (point_one.eqTrans a.eqSymm)
  · have a := delta_unequal i j (Prf.hyp0 : neg (i ≐ j) :: Γ ⊢[PRAAx] neg (i ≐ j))
    exact (point_congr a).eqTrans (point_zero.eqTrans a.eqSymm)

private def down : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

private theorem down_at (A i j : PTm n) :
    Γ ⊢[PRAAx] inst2 down i (pairT A j) ≐ cell A i j := by
  ipra_eval [down,subst_cell]

theorem last_row (A X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] le M i) :
    Γ ⊢[PRAAx] cell (rightMap (adjoint (pad X M N) N N) A N N N) i j ≐ recode (cell A i j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta down N i (pairT A j) hi).eqTrans (recode_congr (down_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody down) N _ (pairT i (pairT A j)) ?_
  ipra_enter [hk] with [hi,e] using [subst_scalarData,subst_adjoint,subst_pad]
  have d := (outer_column (Syn.shift X) hk hi e).eqTrans (delta_symm _ _)
  have r := (adjoint_at _ _ _ _ _ hk hi).eqTrans ((point_congr d).eqTrans (point_delta _ _))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr r (down_at _ _ _).eqSymm).eqTrans
    (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm)

theorem last_square (T X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (a : Γ ⊢[PRAAx] le M i) (b : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] cell (pull T (pad X M N) N) i j ≐ recode (cell T i j) :=
  (last_row _ X hi hj a).eqTrans ((recode_congr (last_column T X hi hj b)).eqTrans
    (recode_eq _ (recode_canonical _)))

#print axioms pull_block
#print axioms last_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding
