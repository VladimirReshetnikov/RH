import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTableRow

/-! The entire native parity sum times its common phase approximates the finite observation matrix in the same order as the Plücker rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableSquare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityPair (frequencyTerm)
open TerminalVacuumJacobiSigmaParityBlock (blockF block determinant)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityCommon (original original_name)
open TerminalVacuumJacobiSigmaParityWaves (modeF)
open TerminalVacuumJacobiSigmaParityGauged (scalarF scalar scalar_name base_name factor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiSigmaParityNativeMinor (entry entry_name restore)
open TerminalVacuumJacobiSigmaParityNativeProgram (payload)
open TerminalVacuumJacobiSigmaParityObservations (observations observed_at)
open TerminalVacuumJacobiSigmaParityTable (table params table_at)
open GaussianNameBounds (U subst_U)
open GaussianNamedFiniteProductFamily (radius family_radius_at subst_radius)
open GaussianRationalFubini (rowBody row_entry)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open TerminalVacuumJacobiSigmaParityNativeProgram (plane_at)
open TerminalVacuumJacobiSigmaParityTableError (inputs cost comparison)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)
open GaussianCoefficientNameBounds (subst_unit)
open GaussianRationalFubini (rowFirst rowSumBody row_sum_at columnFirst)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open TerminalVacuumJacobiSigmaParityTableBudget (budget uniform mass)
open TerminalVacuumJacobiSigmaParityTable (subst_params)
open TerminalVacuumJacobiSigmaParityObservations (line_at observedRows observed)
open TerminalVacuumJacobiSigmaParityRotation (phase)
open TerminalVacuumJacobiSigmaParityTableRow (matrix subst_inputs subst_scalar subst_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square (B d L j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 scalarF j (scalar B b s))
        (observed (two*B) d L j (halfAddress B (a+r)) (b+s) (halfAddress B (a-r)) (b-s)))
      (columnFirst matrix (count L) (count L) (pairT j (params B d L L a b r s)))
      (count L*(count L*budget B d L a b r s)) (unit j) := by
  change Γ ⊢[PRAAx] distanceBounded
    (qmul (ap2 scalarF j (scalar B b s))
      (sum observedRows (count L) (pairT (count L) (pairT j (inputs B d L a b r s))))) _ _ _
  refine distance_congr (sum_multiply _ _ _ _) (GaussianRationalFubini.fubini _ _ _ _)
    (.eqRefl _) (.eqRefl _) ?_
  unfold rowFirst
  apply GaussianRationalRiemannRefinement.sum_distance _ _ _ _ _ _ _ (unit_positive _)
  unfold termsDistance
  ipra_enter [ht] with [hB,hd] using [subst_unit,subst_count,subst_budget,subst_scalar,subst_inputs,subst_params]
  ipra_scope t sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have h := TerminalVacuumJacobiSigmaParityTableRow.row (sh B) (sh d) (sh L) t (sh j)
    (w a) (w b) (w r) (w s) hB hd ht
  have e := row_sum_at (Γ := Δ) matrix t (count (sh L))
    (pairT (sh j) (params (sh B) (sh d) (sh L) (sh L) (w a) (w b) (w r) (w s)))
  simp only [GaussianRationalFubini.row_sum_body_at] at e
  exact distance_congr ((multiply_body_at _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (line_at _ _ _))).eqSymm e.eqSymm (.eqRefl _) (.eqRefl _) h

#print axioms square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableSquare
