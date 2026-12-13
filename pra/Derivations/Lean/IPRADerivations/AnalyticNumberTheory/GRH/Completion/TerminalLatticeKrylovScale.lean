import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovStages

/-! Both the charge and the denominator clearing multiply every
stage by the same scalar. The transition is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open SpreadCodedMatrixAlgebra (matSub_congr same_refl rightMap_sub_left rightMap_sub_right)
open SpreadCodedPAdicIntegrality (matDivisible_of_same matDivisible_congr_exp matDivisible_rightMap)
open TerminalLatticeApprox (via_table)
open SpreadCodedPAdicIntegrality (subst_qDivisible)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement stage)
open GaussianMonicCompanionAction (scalarCompanion column column_lookup
  multiplication_stage_succ multiplication_matrix_cell)
open GaussianPolynomialMonicCompanion (values monicValues)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalIndexedAction (action subst_action)
open SpreadCodedMatrixAlgebra (matScale matScale_at subst_matScale matScale_congr
  matScale_mul rightMap_scale_right rightMap_scale_left)
open RationalGaussianEmbedding (embed_congr embed_multiply subst_embed)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexSplit (dilate dilate_entry subst_dilate)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeApprox (factor weighed subst_factor subst_weighed)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalMonicScalarNorm (multiplicationMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_col (Y c A m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] same Y (matScale c A m m) m m) :
    Γ ⊢[PRAAx] same (col (down Y m) m j) (matScale c (col (down A m) m j) m one) m one := by
  unfold same row
  ipra_enter [hi,ht] with [hj,h] using [subst_col,subst_down,subst_same,subst_matScale]
  have l := slot_range _ _ hi
  refine (col_at _ _ _ _ _ hi ht).eqTrans ((down_at _ _ _ _ hi hj).eqTrans
    ((read h l hj).eqTrans ((matScale_at _ _ _ _ _ _ l hj).eqTrans ?_)))
  exact (qmul_congr (.eqRefl _) ((col_at _ _ _ _ _ hi ht).eqTrans (down_at _ _ _ _ hi hj)).eqSymm).eqTrans
    (matScale_at _ _ _ _ _ _ hi ht).eqSymm

theorem scaled_stages (Y c F H m : PTm n)
    (h : Γ ⊢[PRAAx] same Y (matScale c (action F H m) m m) m m) :
    Γ ⊢[PRAAx] follows (down Y m) (transition F m) m := by
  have f : Γ ⊢[PRAAx] follows (down (action F H m) m) (transition F m) m := stages _ _ _
  unfold follows
  ipra_enter [hj] with [h,f] using [subst_col,subst_down,subst_action,subst_transition,subst_same,
    subst_rightMap,subst_matScale,subst_follows]
  ipra_scope j sh Δ shifting [c]
  ipra_specialize f at j as a with [hj] using [follows,subst_same,subst_col,subst_rightMap]
  refine chain (scaled_col _ _ _ _ _ hj h) (chain (matScale_congr (.eqRefl c') a) ?_)
  exact chain (flip (rightMap_scale_right _ _ _ _ _ _))
    (pre _ _ (flip (scaled_col _ _ _ _ _ (le_trans (le_succ_self _) hj) h)))

theorem lifted_dilation (c A m : PTm n) :
    Γ ⊢[PRAAx] same (lift (dilate c A m) m) (matScale (embed c) (lift A m) m m) m m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_dilate,subst_lift,subst_matScale,subst_embed]
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr (dilate_entry _ _ _ _ _ hi hj)).eqTrans ?_)
  exact (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) (matrix_lookup _ _ _ _ _ hi hj).eqSymm).eqTrans
    (matScale_at _ _ _ _ _ _ hi hj).eqSymm)

theorem cleared_stages (p d c F H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hh : Γ ⊢[PRAAx] rowShape H m zero) :
    Γ ⊢[PRAAx] same (weighed p d (dilate c (multiplicationMatrix F H m) m) m)
      (matScale (qmul (factor p d) (embed c)) (action F H m) m m) m m := by
  have rep : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F H m) m) (action F H m) m m :=
    TerminalInverseColumn.represented _ _ _ hm hf hh
  exact chain (matScale_congr (.eqRefl (factor p d))
    (chain (lifted_dilation _ _ _) (matScale_congr (.eqRefl (embed c)) rep))) (matScale_mul _ _ _ _ _)

#print axioms scaled_col
#print axioms scaled_stages
#print axioms lifted_dilation
#print axioms cleared_stages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
