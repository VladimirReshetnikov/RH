import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModePairs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerCofinal

/-! Assemble all the original odd mode pairs into the signed Cesàro
sum on the conductor. The two mode errors together cost two dyadic units. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFourierOddPeriodization (periodBody)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFlatMatrixSum (flatBody flat_body_at)
open GaussianRationalHorner (positive_product qmul qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaFejerPeriodizedSpectrum (pairFrequency)
open TwistThetaFejerShiftedSpectrum (synthesisData subst_synthesisData synthesis pairBody pair_at)
open TwistThetaOddFejerCesaro (matrix cesaro prefixBody)
open TwistThetaOddFejerFunding (head)
open TwistThetaOddModeEstimate (original_coefficient)
open TwistThetaOddModePairs (phaseData subst_phaseData branch branch_zero pair_match modelRows subst_modelRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedMean (f : PTm 2) (p F r J z : PTm n) : PTm n :=
  qmul (weight one one J) (sum (prefixBody (branch f false) (branch f true)) J (phaseData p F r z))

theorem synthesis_model (f : PTm 2) (p q t c d P J K F u r z : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (small : Γ ⊢[PRAAx] le J P)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (size : Γ ⊢[PRAAx] P ≐ F*u)
    (hr : Γ ⊢[PRAAx] le r F)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p)
    (range : Γ ⊢[PRAAx] le (head t d) K) (hour : Γ ⊢[PRAAx] le (clockCost c K) (unit q))
    (vanish : Γ ⊢[PRAAx] inst2 f zero z ≐ qzero) (models : Γ ⊢[PRAAx] modelRows f p q t c d P J K z) :
    Γ ⊢[PRAAx] distanceBounded
      (synthesis periodBody p P J (r*u) (GaussianFourierOddPeriodization.data q c d P K))
      (signedMean f p F r J z) two (unit t) := by
  let D := (two*J)*unit t
  let x := GaussianFourierOddPeriodization.data q c d P K
  let y := phaseData p F r z
  let m := matrix (branch f false) (branch f true)
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ Common.one_le_two hJ) (unit_positive t)
  have hW := positive_product (Γ := Γ) one J (le_refl _) hJ
  have raw : Γ ⊢[PRAAx] distanceBounded
      (sum (pairBody periodBody) (J*J) (synthesisData p P J (r*u) x))
      (sum (flatBody m) (J*J) (pairT J y)) ((J*J)*num 4) D := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hD
    ipra_enter [hi] with [hJ, small, hF, hu, size, hr, hc, hd, hp, range, hour, vanish, models] using
      [D, x, y, Syn.shift, GaussianFourierOddPeriodization.subst_data, subst_synthesisData, subst_phaseData,
        subst_modelRows, subst_clockCost, subst_unit, head, phaseClock, CharacterRootPhaseCutoffs.phasePrecisionFloor,
        subst_pairT, PTm.subst_mul]
    ipra_scope i sh Δ shifting [p, P, q, t, c, d, J, K, F, u, r, z]
    let X := GaussianFourierOddPeriodization.data q' c' d' P' K'
    let Y := phaseData p' F' r' z'
    let a := quo i J'
    let b := rem i J'
    have ha : Δ ⊢[PRAAx] lt a J' := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hJ) hi
    have hb : Δ ⊢[PRAAx] lt b J' := (div_mod_at (Common.pos_of_one_le hJ)).andE₂
    have lhs := (pair_at (Γ := Δ) periodBody p' P' J' (r'*u') X i).eqTrans
      (qmul_congr (.eqRefl _) (original_coefficient p' q' c' d' P' (pairFrequency P' J' i) K'))
    exact distance_congr lhs.eqSymm (flat_body_at m J' i Y).eqSymm (.eqRefl _) (.eqRefl _)
      (pair_match f p' q' t' c' d' P' J' K' F' u' r' z' a b hJ small hF hu size hr (le_of_lt ha) (le_of_lt hb)
        hc hd hp range hour vanish models)
  have read := cesaro (branch f false) (branch f true) J y hJ
    (branch_zero f false p F r z vanish) (branch_zero f true p F r z vanish)
  have joined := distance_mul_left hW hD (weight_bound one one J (le_refl one) hJ) raw
  refine distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) read) (.eqRefl _) (.eqRefl _) ?_
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hD) (unit_positive t)
    (le_of_eq_add (d := zero) (by unfold D; ipra_ring)) joined

#print axioms synthesis_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeAssembly
