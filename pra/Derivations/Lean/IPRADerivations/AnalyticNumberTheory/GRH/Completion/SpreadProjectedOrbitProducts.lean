import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkIdentityWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRepeatedRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Normalize a translated Gram block against its Bessel matrix. Entrywise subtraction of the principal term commutes with the action on the left, including for noncanonical entries of the acting matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open SpreadGramError (normalized subst_normalized sub_congr unitFraction subst_unitFraction
  unitTable subst_unitTable unit_at unit_cells deviation deviation_at subst_deviation)
open SpreadInducedAction (right_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor (w b t x y : PTm n) :
    Γ ⊢[PRAAx] qmul w (qmul t (qsub (qmul b y) x)) ≐
      qmul t (qsub (qmul b (qmul w y)) (qmul w x)) := by
  ipra_gauss_eq

private theorem normalize_right (U d b i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] qmul b (cell (rightMap U (unitTable d) d d d) i j) ≐
      qmul b (cell U i j) :=
  (qmul_congr (.eqRefl b) (right_at _ _ _ _ _ _ (unit_cells d) hi hj)).eqTrans
    (qmul_recode_right _ _)

theorem normalized_product (U C d b t i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (rightMap U (deviation C d b t) d d d) i j ≐
      normalized b t (cell (rightMap U C d d d) i j) (cell U i j) := by
  unfold normalized
  have e := (qmul_congr (.eqRefl (naturalPoint b))
    (right_map_cell U (unitTable d) d d d i j hi hj).eqSymm).eqTrans
    (normalize_right _ _ _ _ _ hi hj)
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) (sub_congr e (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)))
  unfold scalarDot
  ipra_qsum_congr [hk] with [hj] using [subst_scalarData,subst_unitTable,subst_deviation,
    subst_naturalPoint,subst_unitFraction]
  have u := unit_at _ _ _ hk hj
  have v := deviation_at (Syn.shift C) _ (Syn.shift b) (Syn.shift t) _ _ hk hj
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) v).eqTrans
    ((factor _ _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (sub_congr
      (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) u.eqSymm).eqTrans
        (scalar_body_at _ _ _ _ _).eqSymm))
      (scalar_body_at _ _ _ _ _).eqSymm))))

#print axioms normalized_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
