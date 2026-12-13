import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodAngle
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterHalfTurnReadback
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The order-two phase at residue one is the native additive inverse of one. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectHalfTurn

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterHalfTurnReadback (halfTurnClock half_turn_near_negative_one)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (recode_fixed)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope negativeF negativeData subst_negativeData
  negative_at negative_fast oneF one_at one_fast)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qone qsub_congr)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiNamedPhaseAdd (data name subst_data)
open TerminalVacuumJacobiPhaseName (nameF against_name)
open TerminalVacuumSignedPhaseAdd (remainder_nat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem neg_at (j : PTm n) :
    Γ ⊢[PRAAx] ap2 (negativeF oneF) j (negativeData zero) ≐ qnegative qone :=
  (negative_at oneF zero j).eqTrans ((recode_fixed _ (qsub_canonical _ _)).eqTrans
    ((qsub_congr (.eqRefl _) (one_at _ _)).eqTrans (by ipra_gauss_eq)))

private theorem diagonal (j : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF j (data two (ZT.ofNat one)))
      (ap2 (negativeF oneF) j (negativeData zero)) (productBudget+one) (unit j) := by
  let p := halfTurnClock two j
  have h := Common.one_le_two (Γ := Γ)
  have hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p := by
    unfold p halfTurnClock phasePrecisionFloor
    ipra_le!
  have atOne := (remainder_nat two one h).eqTrans
    (div_mod_unique_at (Common.pos_of_one_le h) (show Γ ⊢[PRAAx] one ≐ two*zero+one by ipra_ring)
      (by ipra_le! : Γ ⊢[PRAAx] lt one two)).andE₂
  have same : Γ ⊢[PRAAx] ap2 nameF j (data two (ZT.ofNat one)) ≐
      ap2 nameF j (TerminalVacuumJacobiPhaseName.data two one) := by
    apply congrAp2 nameF (.eqRefl _)
    unfold data
    ipra_congr (TerminalVacuumJacobiPhaseName.data (var 0) (var 1) : PTm 2)
      with [.eqRefl two,atOne] using [TerminalVacuumJacobiPhaseName.subst_data]
  have read := against_name p two one j j h h hp (le_refl j)
  have near := half_turn_near_negative_one p two one j h (le_refl _) (by ipra_le!) (by ipra_ring) (le_refl _)
  have hE := unit_positive (Γ := Γ) j
  exact distance_congr same.eqSymm (neg_at j).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hE (distance_symmetric _ _ _ _ hE read) near)

theorem half_turn :
    Γ ⊢[PRAAx] crossEquivalent nameF (negativeF oneF) (data two (ZT.ofNat one)) (negativeData zero) := by
  refine equivalent_of_envelope _ _ _ _ (productBudget+one) (name _ _ Common.one_le_two)
    (negative_fast _ _ (one_fast _)) ?_
  unfold rawDiagonal
  ipra_enter using [subst_data,ZT.subst_ofNat,subst_negativeData,productBudget,pw]
  exact diagonal (var 0)

#print axioms half_turn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectHalfTurn
