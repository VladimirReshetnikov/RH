import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeName
import IPRADerivations.Core.BinderTactics

/-! Pay independently later finite clocks and transport the positive
derivative margin to the actual origin-normalized Jacobi derivative
name at the real half-period. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeNameApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianBoundedInverseApartness (factor_lower lower_under_half_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameReciprocal (anchor apart)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiCofinal (head head_mono)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiDerivativeName (nameF data name_at)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiDerivativeSchedule (phase gaussian coefficient cutoff originCutoff observation paid)
open TerminalVacuumJacobiNormalizedDerivativeCofinal (derivative ready cost cost_positive)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (apart_at cap_positive)
open TerminalVacuumJacobiSigmaDerivativeApart (radialDenominator valueFloor snapshot_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

def exponent (d H : PTm n) := (H*H+one)*d
def denominatorBound (d H : PTm n) :=
  (two*(num 32*radialDenominator (exponent d H)))*TerminalVacuumJacobiWindowBound.cap

def height (d H : PTm n) := binaryLength (two*denominatorBound d H)

private theorem denominator_positive (d H : PTm n) :
    Γ ⊢[PRAAx] le one (denominatorBound d H) := by
  have power : Γ ⊢[PRAAx] le one (radialDenominator (exponent d H)) :=
    GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  unfold denominatorBound
  exact positive_product _ _ (positive_product _ _ Common.one_le_two (positive_product _ _ (by ipra_le!) power))
    (le_add_right _ _)

/-- Recover the actual name's observation from a larger finite cutoff
with independently paid phase and Gaussian clocks. The apartness
radius remains independent of those later choices. -/
theorem observation_floor (d H E : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (paidE : Γ ⊢[PRAAx] le (two*denominatorBound d H) E) :
    Γ ⊢[PRAAx] lower (observation two d H one E Z1 Z0) (num 42) (two*denominatorBound d H) := by
  let K := cutoff d one E
  let L := originCutoff d one E
  let r := coefficient two d H one E
  let p := phase two d H one E
  let q := gaussian two d H one E
  let F := cost d one*E
  let p' := p+TerminalVacuumJacobiSigmaDerivativeApart.phaseFloor n
  let q' := (q+num 6*succ K)+valueFloor (exponent d H) K
  let c := numerator d r
  let e := denominator r
  let D := derivativeWindow p' q' two c e H r (succ K) Z1 Z0
  let O := normalizer p q c e (succ L)
  let V := derivative p' q' p q r two d H (succ K) L Z1 Z0
  let A := denominatorBound d H
  have hA := denominator_positive (Γ := Γ) d H
  have hE := le_trans (positive_product _ _ Common.one_le_two hA) paidE
  have original : Γ ⊢[PRAAx] ready p q p q r two d H one K L E := paid two d H one E
  have rows := original.andE₁
  have pLater : Γ ⊢[PRAAx] le p p' := le_add_right _ _
  have qLater : Γ ⊢[PRAAx] le q q' := le_trans (le_add_right _ _) (le_add_right _ _)
  have qPaid : Γ ⊢[PRAAx] le (num 6*succ K) q' := le_trans (le_add_left _ _) (le_add_right _ _)
  have next : Γ ⊢[PRAAx] ready p' q' p q r two d H one (succ K) L E :=
    .andI (.andI (le_trans rows.andE₁ (le_succ_self K))
      (.andI (le_trans rows.andE₂.andE₁ pLater) (.andI (le_trans rows.andE₂.andE₂.andE₁ qLater)
        (.andI rows.andE₂.andE₂.andE₂.andE₁ qPaid)))) original.andE₂
  have band : Γ ⊢[PRAAx] le (zabs (Z0 : ZT n)) (two*one) := le_congr (zabs_ofNat zero).eqSymm (.eqRefl _) (zero_le _)
  have close := TerminalVacuumJacobiNormalizedDerivativeCofinal.cofinal p p' q q' p p q q r r
    two d H one K (succ K) L L E zero Z1 Z0 Common.one_le_two hd band hE original next
  have raw := snapshot_apart p' q' d r H r K hd (le_add_left _ _) (le_add_left _ _)
  have base := original.andE₂.andE₁
  have hF := positive_product _ _ (cost_positive d one) hE
  have cut := le_trans (head_mono one F hF) base.andE₁
  have range := coefficient_range d r hd
  have cd := le_trans (by ipra_le! : Γ ⊢[PRAAx] le e (two*e)) range.andE₂.andE₁
  have cap := TerminalVacuumJacobiWindowBound.uniform_bound p q one c e (succ L) Z0 Z0
    (le_refl one) range.andE₁ cd cut base.andE₂.andE₂.andE₂.andE₂
  have inv := apart_at d r p q L hd original.andE₂.andE₂.andE₁ original.andE₂.andE₂.andE₂
  have inverseIdentity := reciprocal_identity_of_lower O one _ (le_refl one) (cap_positive d) inv
  have cancel : Γ ⊢[PRAAx] qmul V O ≐ D :=
    (qmul_congr (qmul_commutative (reciprocal O) D) (.eqRefl O)).eqTrans
      ((qmul_associative D (reciprocal O) O).eqTrans
        ((qmul_congr (.eqRefl D) ((qmul_commutative (reciprocal O) O).eqTrans inverseIdentity)).eqTrans
          (qmul_one_right D (sum_canonical _ _ _))))
  have bound := factor_lower V O (num 42) (two*(num 32*radialDenominator (exponent d H)))
    TerminalVacuumJacobiWindowBound.cap (by
      exact positive_product _ _ Common.one_le_two (positive_product _ _ (by ipra_le!)
        (GaussianFactorBudget.power_positive _ _ (by ipra_le!))))
    (le_add_right _ _) (lower_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) raw) cap
  have price : Γ ⊢[PRAAx] le ((two*A)*one) (num 42*E) := by
    ipra_le sl paidE+41*Groth.ι (Q.mk Γ E)
  exact lower_under_half_error _ _ _ _ _ _ hA hE bound close price

/-- A computable anchor for the actual derivative name, prior to
the remaining removal of chart damping and sigma derivative
normalization. -/
theorem derivative_apart (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart nameF (height d H) (data two d H one Z1 Z0) := by
  let b := height d H
  let M := unit b
  let E := unit (anchor b)
  have pay : Γ ⊢[PRAAx] le (two*denominatorBound d H) M :=
    (binary_length_correct (two*denominatorBound d H)).andE₁
  have late : Γ ⊢[PRAAx] le M E := unit_monotone (le_add_right _ _)
  have hM := unit_positive (Γ := Γ) b
  have floor := observation_floor d H E hd (le_trans pay late)
  have read := name_at (Γ := Γ) (anchor b) two d H one Z1 Z0
  have size : Γ ⊢[PRAAx] le (one*(two*denominatorBound d H)) (num 42*M) := by
    ipra_le sl pay+41*Groth.ι (Q.mk Γ M)
  exact lower_mono _ _ _ _ _ (positive_product _ _ Common.one_le_two (denominator_positive d H)) hM size
    (lower_congr read.eqSymm (.eqRefl _) (.eqRefl _) floor)

#print axioms observation_floor
#print axioms derivative_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeNameApart
