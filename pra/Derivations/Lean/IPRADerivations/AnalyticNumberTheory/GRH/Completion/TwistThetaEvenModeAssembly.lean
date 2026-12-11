import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenModeCesaro
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenFejerCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModePairs

/-! The translated even synthesis compares to the actual Gaussian
coefficient model for each oriented mode, including its diagonal. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenModeAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveGram (frequency)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFourierPeriodization (periodBody period_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFlatMatrixSum (flatBody flat_body_at)
open GaussianRationalHorner (positive_product qmul qadd qmul_canonical canonical_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left_one distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCyclicFourierShift (row_at shiftPhase)
open TwistThetaEvenModeCesaro (matrix above below opposite cesaro)
open TwistThetaFejerPairAssembly (coefficientModels coefficient_model_at subst_coefficientModels)
open TwistThetaFejerPeriodizedSpectrum (pairFrequency)
open TwistThetaFejerShiftedSpectrum (synthesisData subst_synthesisData synthesis pairBody pair_at)
open TwistThetaOddFejerCesaro (prefixBody)
open TwistThetaOddModePairs (phaseData subst_phaseData branch branch_at)
open TwistThetaOddModePhase (mode_bound positive_phase negative_phase)
open TwistThetaPeriodizedFourierFold (coefficient subst_data coefficient_row_at)
open TwistThetaPeriodizedModeReflection (positive_pair_coefficient negative_pair_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem original_coefficient (p q c d P j K : PTm n) :
    Γ ⊢[PRAAx] TwistThetaCyclicFourierShift.coefficient periodBody p P j
      (GaussianFourierPeriodization.data q c d P K) ≐ coefficient p q c d P j K := by
  apply qmul_congr (.eqRefl _)
  ipra_qsum_congr [_live] using [Syn.shift, subst_data, GaussianFourierPeriodization.subst_data,
    TwistThetaCyclicFourierShift.subst_data]
  ipra_scope r sh Δ shifting [p, q, c, d, P, j, K]
  let y := GaussianFourierPeriodization.data q' c' d' P' K'
  exact (row_at (Γ := Δ) periodBody p' P' j' y r).eqTrans
    ((qmul_congr (.eqRefl _) (period_at q' c' d' P' K' r)).eqTrans
      (coefficient_row_at p' q' c' d' P' j' K' r).eqSymm)

private theorem pair_match (f : PTm 2) (p q c d P J K F u r z a b A D : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (small : Γ ⊢[PRAAx] le J P)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (size : Γ ⊢[PRAAx] P ≐ F*u)
    (hr : Γ ⊢[PRAAx] le r F) (ha : Γ ⊢[PRAAx] le a J) (hb : Γ ⊢[PRAAx] le b J)
    (hp : Γ ⊢[PRAAx] le (phaseClock zero) p) (hD : Γ ⊢[PRAAx] le one D)
    (models : Γ ⊢[PRAAx] coefficientModels f p q c d P J K z A D) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (shiftPhase p P (frequency P a b) (r*u)) (coefficient p q c d P (frequency P a b) K))
      (inst3 (matrix (branch f false) (branch f true)) a b (phaseData p F r z)) (two*A) D := by
  let x := phaseData p F r z
  have hP := le_trans hJ small
  have room := le_trans hb small
  have hphase := mode_bound p P (frequency P a b) (monus P (r*u)) hP hp
  ipra_rcases lt_or_le b a as up | down with [hD, hP, hF, hu, size, hr, ha, hb, room, models, hphase]
  · let j := monus a b
    have hj := le_trans (Common.monus_le_self a b) ha
    have row := coefficient_model_at f p q c d P J K z A D j models hj
    have lhs := qmul_congr (.eqRefl (shiftPhase p P (frequency P a b) (r*u))) (positive_pair_coefficient p q c d P a b K hP room (le_of_lt up))
    have rhs := (above (branch f false) (branch f true) a b x up).eqTrans
      ((branch_at f false p F r z j).eqTrans
        (qmul_congr (positive_phase p P F u a b r hF hu size hr room (le_of_lt up)).eqSymm (.eqRefl _)))
    exact distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _) (distance_mul_left_one hD hphase row)
  · let j := monus b a
    have hj := le_trans (Common.monus_le_self b a) hb
    have row := coefficient_model_at f p q c d P J K z A D j models hj
    have lhs := qmul_congr (.eqRefl (shiftPhase p P (frequency P a b) (r*u))) (negative_pair_coefficient p q c d P a b K hP room down)
    have rhs := (below (branch f false) (branch f true) a b x down).eqTrans
      ((branch_at f true p F r z j).eqTrans
        (qmul_congr (negative_phase p P F u a b r hF hu size hr room down).eqSymm (.eqRefl _)))
    exact distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _) (distance_mul_left_one hD hphase row)

def mean (f : PTm 2) (p F r J z : PTm n) : PTm n :=
  let x := phaseData p F r z
  let H := prefixBody (branch f false) (opposite (branch f true))
  qadd (inst2 (branch f true) zero x) (qmul (weight one one J) (sum H J x))

theorem synthesis_model (f : PTm 2) (p q t c d P J K F u r z A D : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (small : Γ ⊢[PRAAx] le J P)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (size : Γ ⊢[PRAAx] P ≐ F*u)
    (hr : Γ ⊢[PRAAx] le r F) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p) (hD : Γ ⊢[PRAAx] le one D)
    (models : Γ ⊢[PRAAx] coefficientModels f p q c d P J K z A D)
    (paid : Γ ⊢[PRAAx] le (two*A*J*unit t) D) :
    Γ ⊢[PRAAx] distanceBounded
      (synthesis periodBody p P J (r*u) (GaussianFourierPeriodization.data q c d P K))
      (mean f p F r J z) one (unit t) := by
  let x := GaussianFourierPeriodization.data q c d P K
  let y := phaseData p F r z
  let m := matrix (branch f false) (branch f true)
  have hW := positive_product (Γ := Γ) one J (le_refl _) hJ
  have raw : Γ ⊢[PRAAx] distanceBounded
      (sum (pairBody periodBody) (J*J) (synthesisData p P J (r*u) x))
      (sum (flatBody m) (J*J) (pairT J y)) ((J*J)*(two*A)) D := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hD
    ipra_enter [hi] with [hJ, small, hF, hu, size, hr, hp, hD, models] using
      [x, y, Syn.shift, GaussianFourierPeriodization.subst_data, subst_synthesisData, subst_phaseData,
        subst_coefficientModels, phaseClock, CharacterRootPhaseCutoffs.phasePrecisionFloor, subst_pairT]
    ipra_scope i sh Δ shifting [p, P, q, c, d, J, K, F, u, r, z, A, D]
    let X := GaussianFourierPeriodization.data q' c' d' P' K'
    let Y := phaseData p' F' r' z'
    let a := quo i J'
    let b := rem i J'
    have ha : Δ ⊢[PRAAx] lt a J' := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hJ) hi
    have hb : Δ ⊢[PRAAx] lt b J' := (div_mod_at (Common.pos_of_one_le hJ)).andE₂
    have lhs := (pair_at (Γ := Δ) periodBody p' P' J' (r'*u') X i).eqTrans
      (qmul_congr (.eqRefl _) (original_coefficient p' q' c' d' P' (pairFrequency P' J' i) K'))
    exact distance_congr lhs.eqSymm (flat_body_at m J' i Y).eqSymm (.eqRefl _) (.eqRefl _)
      (pair_match f p' q' c' d' P' J' K' F' u' r' z' a b A' D' hJ small hF hu size hr
        (le_of_lt ha) (le_of_lt hb) hp hD models)
  have can := canonical_congr (Γ := Γ) (branch_at f true p F r z zero) (qmul_canonical _ _)
  have read := cesaro (branch f false) (branch f true) J y hJ can
  have joined := distance_mul_left hW hD (weight_bound one one J (le_refl one) hJ) raw
  refine distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) ?_
  refine distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hD) (unit_positive t) ?_ joined
  ipra_le Groth.ι (Q.mk _ J)*sl paid

#print axioms synthesis_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenModeAssembly
