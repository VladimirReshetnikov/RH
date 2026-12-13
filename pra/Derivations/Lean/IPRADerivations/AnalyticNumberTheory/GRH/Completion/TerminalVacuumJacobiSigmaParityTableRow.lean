import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTableBudget

/-! Control a full row of the transposed Plücker observation matrix using the common phase. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableRow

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst inputs [TerminalVacuumJacobiSigmaParityNativeProgram.subst_payload,
  TerminalVacuumJacobiSigmaCoordinates.subst_halfAddress,ZT.subst_add,ZT.subst_sub]
ipra_subst phase [TerminalVacuumJacobiNamedPhaseAdd.subst_data,
  TerminalVacuumJacobiSummand.subst_phaseOrder,TerminalVacuumJacobiSigmaCoordinates.subst_gaugeIndex]
ipra_subst scalar [GaussianNameArithmetic.subst_multiplyData,ZT.subst_add,ZT.subst_sub]
ipra_subst mass
ipra_subst budget [subst_U,subst_count]

def matrix : PTm 3 :=
  ap2 blockF (fstT (var 2)) (inst2 table (var 0) (pairT (var 1) (sndT (var 2))))

theorem matrix_at (t u j x : PTm n) : Γ ⊢[PRAAx]
    inst3 matrix t u (pairT j x) ≐ ap2 blockF j (inst2 table t (pairT u x)) := by
  simp only [inst3,matrix,subst_ap2,subst_inst2,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrAp2 _ (fst_pair _ _) (TerminalVacuumJacobiSigmaParityInterleave.inst_congr _
    (.eqRefl _) (congrPairT (.eqRefl _) (snd_pair _ _)))

theorem row (B d L t j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] lt t (count L)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 scalarF j (scalar B b s))
        (sum observations (count L) (pairT t (pairT j (inputs B d L a b r s)))))
      (sum (rowBody matrix) (count L) (pairT t (pairT j (params B d L L a b r s))))
      (count L*budget B d L a b r s) (unit j) := by
  refine distance_congr (sum_multiply _ _ _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  apply GaussianRationalRiemannRefinement.sum_distance _ _ _ _ _ _ _ (unit_positive _)
  unfold termsDistance
  ipra_enter [hu] with [hB,hd,ht] using [subst_unit,subst_count,subst_budget,subst_scalar,subst_inputs,subst_params]
  ipra_scope u sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have h := uniform (sh B) (sh d) (sh L) (sh t) u (sh j) (w a) (w b) (w r) (w s) hB hd ht hu
  have e := (row_entry (Γ := Δ) matrix (sh t) u
    (pairT (sh j) (params (sh B) (sh d) (sh L) (sh L) (w a) (w b) (w r) (w s)))).eqTrans
      (matrix_at _ _ _ _)
  simp only [GaussianRationalFubini.row_body_at] at e
  exact distance_congr (multiply_body_at _ _ _ _).eqSymm e.eqSymm (.eqRefl _) (.eqRefl _) h

#print axioms matrix_at
#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableRow
