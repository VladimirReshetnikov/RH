import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRaw

/-! Compute a translated discrepancy by translating the two
original matrices separately. The calculation is entrywise
and requires no shape or unitarity assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open SpreadGramError (centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read chain flip pre post)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData scalarDot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem raw_at (A U d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (raw A U d) i j ≐
      qsub (cell A i j) (qmul (naturalPoint d) (cell U i j)) := by
  refine (centered_at _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_rw [dilate_at U d d i j hi hj] using [SpreadGramError.subst_quotient]
  have h : Γ ⊢[PRAAx] le one one := le_refl _
  unfold quotient unitFraction
  ipra_gauss_eq with [h]

private theorem factor (w d x y : PTm n) :
    Γ ⊢[PRAAx] qmul w (qsub x (qmul (naturalPoint d) y)) ≐
      qsub (qmul w x) (qmul (naturalPoint d) (qmul w y)) := by
  ipra_gauss_eq

theorem raw_left_at (V A U d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (rightMap V (raw A U d) d d d) i j ≐
      qsub (cell (rightMap V A d d d) i j) (qmul (naturalPoint d) (cell (rightMap V U d d d) i j)) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (sub_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
      (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)))
  unfold scalarDot
  ipra_qsum_congr [hk] with [hj] using [subst_scalarData,subst_raw,subst_naturalPoint]
  have e := raw_at (Syn.shift A) (Syn.shift U) _ _ _ hk hj
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
    ((factor _ _ _ _).eqTrans (sub_congr (scalar_body_at _ _ _ _ _).eqSymm
      (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm))))

theorem raw_left (V A U H W d : PTm n)
    (a : Γ ⊢[PRAAx] same H (rightMap V A d d d) d d)
    (u : Γ ⊢[PRAAx] same W (rightMap V U d d d) d d) :
    Γ ⊢[PRAAx] same (raw H W d) (rightMap V (raw A U d) d d d) d d := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [a,u] using [subst_raw,subst_cell,subst_rightMap,subst_same]
  exact (raw_at _ _ _ _ _ hi hj).eqTrans ((sub_congr (read a hi hj)
    (qmul_congr (.eqRefl _) (read u hi hj))).eqTrans (raw_left_at _ _ _ _ _ _ hi hj).eqSymm)

#print axioms raw_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
