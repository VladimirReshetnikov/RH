import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedSpatialPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddPeriodizedOriginalMoment
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierEnlargedSpatialBudget

/-! An explicit common panel enlargement pays the spatial comparison
uniformly over all retained Fourier frequencies. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddPeriodizedSpatialPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianFourierSpatialContinuity (variationNumerator)
open GaussianFourierOddSpatialContinuity (firstVariation)
open TwistThetaPeriodizedSpatialPayment (stepCost clockCost)
open GaussianRationalHorner (positive_product)
open TwistThetaOddPeriodizedOriginalMoment (spatialNumerator spatialDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- The precision requirement can be chosen from the common chart and
an absolute frequency-ratio bound, before choosing an individual mode. -/
def enlargement (t s R c C K W : PTm n) : PTm n :=
  one+unit s+
    (num 20*K+num 8*K*K+two*(C*C)*(K*stepCost R c K W+num 6)+two*C*(K*clockCost R))*unit t

theorem enlargement_positive (t s R c C K W : PTm n) :
    Γ ⊢[PRAAx] le one (enlargement t s R c C K W) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

theorem late_clock (t s R c C K W q : PTm n)
    (clock : Γ ⊢[PRAAx] le (enlargement t s R c C K W) (unit q)) :
    Γ ⊢[PRAAx] le s q := by
  have early : Γ ⊢[PRAAx] le (unit s) (unit q) :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) clock
  have order := lt_or_le (Γ := Γ) q s
  ipra_rcases order as before | done with [early]
  · have advance := dyadic_monotone (succ q) s before
    let Δ := lt q s :: Γ
    have twice : Δ ⊢[PRAAx] le (two*unit q) (unit q) :=
      le_congr ((pw_succ two q).eqTrans (mul_comm _ _)) (.eqRefl _) (le_trans advance early)
    have impossible : Δ ⊢[PRAAx] le one zero := by ipra_le sl twice+sl (unit_positive (Γ := Δ) q)
    exact lt_irrefl zero _ impossible
  · exact done

/-- The complete spatial comparison fits five dyadic units at the
chosen tolerance, including endpoints and clock changes. -/
theorem spatial_payment (q t s R c C E N J K W : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hJ : Γ ⊢[PRAAx] le one J)
    (left : Γ ⊢[PRAAx] le (num 12*unit t) E)
    (mesh : Γ ⊢[PRAAx] le (enlargement t s R c C K W) N)
    (hour : Γ ⊢[PRAAx] le N (unit q)) :
    Γ ⊢[PRAAx] le (spatialNumerator q R c C E N J K W*unit t) (num 5*spatialDenominator q E N J) := by
  let V := unit t
  let U := unit q
  let P := (E*N)*J
  let D := E*(P*U)
  let A := K*stepCost R c K W+num 6
  let B := K*clockCost R
  let z := enlargement t s R c C K W
  have first : Γ ⊢[PRAAx] le (num 20*K*V) z := by
    change Γ ⊢[PRAAx] le _ (one+unit s+(num 20*K+num 8*K*K+two*(C*C)*A+two*C*B)*unit t)
    ipra_le 1+𝔞 (unit s)+(8*(𝔞 K)^2+2*(𝔞 C)^2*𝔞 A+2*𝔞 C*𝔞 B)*𝔞 V
  have second : Γ ⊢[PRAAx] le (num 8*K*K*V) z := by
    change Γ ⊢[PRAAx] le _ (one+unit s+(num 20*K+num 8*K*K+two*(C*C)*A+two*C*B)*unit t)
    ipra_le 1+𝔞 (unit s)+(20*𝔞 K+2*(𝔞 C)^2*𝔞 A+2*𝔞 C*𝔞 B)*𝔞 V
  have fourth : Γ ⊢[PRAAx] le (two*(C*C)*A*V) z := by
    change Γ ⊢[PRAAx] le _ (one+unit s+(num 20*K+num 8*K*K+two*(C*C)*A+two*C*B)*unit t)
    ipra_le 1+𝔞 (unit s)+(20*𝔞 K+8*(𝔞 K)^2+2*𝔞 C*𝔞 B)*𝔞 V
  have fifth : Γ ⊢[PRAAx] le (two*C*B*V) z := by
    change Γ ⊢[PRAAx] le _ (one+unit s+(num 20*K+num 8*K*K+two*(C*C)*A+two*C*B)*unit t)
    ipra_le 1+𝔞 (unit s)+(20*𝔞 K+8*(𝔞 K)^2+2*(𝔞 C)^2*𝔞 A)*𝔞 V
  have hP : Γ ⊢[PRAAx] le N P :=
    le_congr (one_mul N) (by unfold P; ipra_ring) (mul_le_mul_right N (positive_product _ _ hE hJ))
  have ht₁ := le_trans first (le_trans mesh hP)
  have ht₂ := le_trans second (le_trans mesh hour)
  have ht₄ := le_trans fourth mesh
  have ht₅ := le_trans fifth (le_trans mesh hour)
  have pay₁ : Γ ⊢[PRAAx] le (num 20*K*U*E*V) D := by
    unfold D
    ipra_le 𝔞 E*𝔞 U*sl ht₁
  have pay₂ : Γ ⊢[PRAAx] le (num 8*K*K*P*E*V) D := by
    unfold D
    ipra_le 𝔞 E*𝔞 P*sl ht₂
  have pay₃ : Γ ⊢[PRAAx] le (num 12*(P*U)*V) D := by
    unfold D
    change Γ ⊢[PRAAx] le (num 12*V) E at left
    ipra_le 𝔞 P*𝔞 U*sl left
  have pay₄ : Γ ⊢[PRAAx] le (two*C*(A*(C*J)*U)*V) D := by
    unfold D P
    ipra_le 𝔞 J*𝔞 U*sl ht₄+𝔞 N*𝔞 J*𝔞 U*(𝔞 E+1)*sl hE
  have pay₅ : Γ ⊢[PRAAx] le (two*C*(B*P)*V) D := by
    unfold D
    ipra_le 𝔞 P*sl ht₅+𝔞 P*𝔞 U*sl hE
  have paid : Γ ⊢[PRAAx] le
      ((num 20*K*U*E+num 8*K*K*P*E+num 12*(P*U)+two*C*(A*(C*J)*U)+two*C*(B*P))*V) (num 5*D) := by
    ipra_le sl pay₁+sl pay₂+sl pay₃+sl pay₄+sl pay₅
  exact le_congr (by unfold spatialNumerator firstVariation variationNumerator A B stepCost clockCost P U V; ipra_ring)
    (.eqRefl _) paid

#print axioms late_clock
#print axioms spatial_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddPeriodizedSpatialPayment
