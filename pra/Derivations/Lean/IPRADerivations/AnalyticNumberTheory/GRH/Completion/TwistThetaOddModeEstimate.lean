import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCyclicFourierShift

/-! The coefficient of the actual odd periodization has the predicted
sign at a negative frequency, up to the single finite endpoint. Its
cost remains bounded after all retained modes have been summed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeEstimate

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveGram (frequency subst_frequency)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierOddPeriodization (periodBody period_at)
open GaussianFourierOddPeriodizationIncrement (seam_distance)
open GaussianFourierOddPeriodizationTail (clockCost node_decay)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRiemannRefinement (weight_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaCyclicFourierShift (row_at)
open TwistThetaOddFejerFunding (head head_funded coefficientError)
open TwistThetaOddModeReflection (complement_error)
open TwistThetaOddPeriodizedFourierFold (coefficient data subst_data coefficient_row_at)
open TwistThetaPeriodizedModeReflection (root_congr)
open TwistThetaSignedPeriodizedRows (positive_pair_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem original_coefficient (p q c d P j K : PTm n) :
    Γ ⊢[PRAAx] TwistThetaCyclicFourierShift.coefficient periodBody p P j
      (GaussianFourierOddPeriodization.data q c d P K) ≐ coefficient p q c d P j K := by
  apply qmul_congr (.eqRefl _)
  ipra_qsum_congr [_live] using [Syn.shift, subst_data, GaussianFourierOddPeriodization.subst_data,
    TwistThetaCyclicFourierShift.subst_data]
  ipra_scope r sh Δ
  let y := GaussianFourierOddPeriodization.data (sh q) (sh c) (sh d) (sh P) (sh K)
  exact (row_at (Γ := Δ) periodBody (sh p) (sh P) (sh j) y r).eqTrans
    ((qmul_congr (.eqRefl _) (period_at (sh q) (sh c) (sh d) (sh P) (sh K) r)).eqTrans
      (coefficient_row_at (sh p) (sh q) (sh c) (sh d) (sh P) (sh j) (sh K) r).eqSymm)

theorem positive_coefficient (p q c d P a b K : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] coefficient p q c d P (frequency P a b) K ≐ coefficient p q c d P (monus a b) K := by
  apply qmul_congr (.eqRefl _)
  ipra_qsum_congr [_live] with [hP, hb, ordered] using [Syn.shift, subst_data, subst_frequency, PTm.subst_monus]
  ipra_scope r sh Δ
  have entry := positive_pair_residue (sh P) (sh a) (sh b) r hP hb ordered
  exact (coefficient_row_at (sh p) (sh q) (sh c) (sh d) (sh P) (frequency (sh P) (sh a) (sh b)) (sh K) r).eqTrans
    ((qmul_congr (root_congr (sh p) (sh P) entry) (.eqRefl _)).eqTrans
      (coefficient_row_at (sh p) (sh q) (sh c) (sh d) (sh P) (monus (sh a) (sh b)) (sh K) r).eqSymm)

theorem complement_paid (p q t c d P J j K : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] le one J)
    (size : Γ ⊢[PRAAx] le J P) (hj : Γ ⊢[PRAAx] le j J) (range : Γ ⊢[PRAAx] le (head t d) K)
    (hour : Γ ⊢[PRAAx] le (clockCost c K) (unit q)) :
    Γ ⊢[PRAAx] distanceBounded (coefficient p q c d P (monus P j) K)
      (qnegative (coefficient p q c d P j K)) one ((two*J)*unit t) := by
  let D := (c*c)*(K*K)
  have hP := le_trans hJ size
  have hK := le_trans (Common.one_le_succ _) range
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hc, hK] using [D]
  have hW := positive_product (Γ := Γ) one P (le_refl one) hP
  have endBound := node_decay q (K*P) P c d K K hP hc hd hK (le_refl _)
    (mul_le_mul_right _ (le_succ_self _)) (le_refl _) hour
  have seam := distance_symmetric _ _ _ _ hD (seam_distance q c d P K _ D hP hD endBound)
  have value := bounded_product _ _ _ _ _ _ hW hD (weight_bound one one P (le_refl one) hP) seam
  have width : Γ ⊢[PRAAx] le (head t d) (K*K) := le_trans range
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right K hK))
  have endpoint : Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) D :=
    le_trans (head_funded t c d hc) (mul_le_mul_left (c*c) width)
  have paid : Γ ⊢[PRAAx] le ((one*(two*(num 6*(d*d))))*((two*J)*unit t)) (one*((one*P)*D)) := by
    ipra_le sl (Common.mul_le_mul size endpoint)+84*𝔞 J*(𝔞 d)^2*𝔞 (unit t)
  have hT := positive_product (Γ := Γ) (two*J) (unit t)
    (positive_product _ _ Common.one_le_two hJ) (unit_positive t)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hD) hT paid
    (bound_congr (complement_error p q c d P j K hP (le_trans hj size)).eqSymm (.eqRefl _) (.eqRefl _) value)

#print axioms original_coefficient
#print axioms positive_coefficient
#print axioms complement_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeEstimate
