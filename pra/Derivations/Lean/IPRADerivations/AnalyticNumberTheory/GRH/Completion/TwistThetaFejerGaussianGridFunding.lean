import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCofinalInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalFourier

/-! The common Gaussian grid covers the fixed head and pays the
complete finite lattice tail at its own observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerGaussianGridFunding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEvenMomentWholeLine (endpoints_cofinal)
open GaussianFastValueCut (exponent)
open GaussianFourierEnlargedSpatialBudget (endpoint_geometry spatial_panels spatial_clock)
open GaussianRationalHorner (positive_product)
open TwistThetaFejerCofinalInputs (head modes accuracy length_funded)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaPeriodizedCofinalFourier (grid ratioCap panelMultiplier piClock phaseClock)
open TwistThetaPeriodizedSpatialPayment (stepCost clockCost enlargement enlargement_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem grid_funded (t c d x : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) :
    let J := modes t c d
    let g := grid (accuracy t c d) J c d x
    let K := g.height
    let P := (g.spatialDenominator*g.spatialPanels)*J
    let N := head t d
    Γ ⊢[PRAAx] (le J P ⋏ le N K) ⋏
      le (two*c*(K*K)) (unit g.clock) ⋏ le (num 28*N*unit t) (unit g.clock) := by
  intro J g K P N
  let a := accuracy t c d
  let b := ratioCap J
  let h := piClock a J c d x
  let e := two*piNumerator h
  let B := piDenominator h
  let s := phaseClock a J c d
  let E := g.spatialDenominator
  let C := g.width
  let R := g.phaseRadius
  let m := g.spatialPanels
  let q := g.clock
  let w := panelMultiplier a J c d
  let W := stepCost R c K b
  let V := clockCost R
  have hJ : Γ ⊢[PRAAx] le one J := Common.one_le_succ _
  have hw : Γ ⊢[PRAAx] le one w := enlargement_positive _ _ _ _ _ _ _
  have hb : Γ ⊢[PRAAx] le one B := (pi_guard h).andE₁
  have he : Γ ⊢[PRAAx] le one e := by
    have lower : Γ ⊢[PRAAx] le (two*B) (piNumerator h) := (pi_guard h).andE₂
    unfold e
    ipra_le 3+4*sl hb+2*sl lower
  have chart := endpoint_geometry (Γ := Γ) w b a J e B c d hd
  have paidLeft : Γ ⊢[PRAAx] le (num 12*unit a) E := chart.andE₂.andE₂
  have hE₂ : Γ ⊢[PRAAx] le two E := by
    have hU := unit_positive (Γ := Γ) a
    ipra_le 10+12*sl hU+sl paidLeft
  have hE := le_trans (le_succ_self (Γ := Γ) one) hE₂
  have mesh : Γ ⊢[PRAAx] le w m :=
    (spatial_panels w b a J zero e B c d hw hJ he hb (zero_le J) hd).andE₁
  have later := le_trans mesh (spatial_clock w b a J e B c d)
  have hEN := positive_product (Γ := Γ) E m hE (le_trans hw mesh)
  have fullMesh : Γ ⊢[PRAAx] le J P :=
    le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J hEN)
  have timeDepth : Γ ⊢[PRAAx] le a g.cutoff := by
    let u := g.residual+num 3
    have early : Γ ⊢[PRAAx] le a (exponent (num 24) a) := le_add_right _ _
    have cutoff : Γ ⊢[PRAAx] le (exponent (num 24) a) g.cutoff :=
      le_trans (le_add_right _ (exponent (num 18*b) u)) (le_add_right _ _)
    exact le_trans early cutoff
  have time := le_trans timeDepth (endpoints_cofinal g.cutoff zero c d hd).andE₂
  have bound : Γ ⊢[PRAAx] le (N+num 28*N*unit t) K := le_trans (length_funded t c d) time
  have early : Γ ⊢[PRAAx] le N K := le_trans (le_add_right _ _) bound
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hK := le_trans hN early
  have width : Γ ⊢[PRAAx] le K C := by
    have endpoint : Γ ⊢[PRAAx] one+C ≐ E*K := chart.andE₁
    have boundary := natEq endpoint
    ipra_simps
    ipra_le 𝔞 K*sl hE₂+sl hK using linear_combination boundary
  have rate : Γ ⊢[PRAAx] le c W := by
    unfold W stepCost
    ipra_le 47*𝔞 c+48*𝔞 c*sl hK+
      2*(𝔞 (GaussianCyclicExponentialSamples.sampleBound R)+𝔞 GaussianNameRingLaws.three)*𝔞 b
  have oldTail : Γ ⊢[PRAAx] le (two*c*(K*K)) (two*(C*C)*W) := by
    ipra_le 2*sl (Common.mul_le_mul (Common.mul_le_mul width width) rate)
  have extra : Γ ⊢[PRAAx] le (two*(C*C)*W) w := by
    have read : w = enlargement a s R c C K b := rfl
    rw [read]
    unfold enlargement
    ipra_le 1+𝔞 (unit s)+(20+8*𝔞 K+2*𝔞 C*𝔞 V)*𝔞 (unit a)+
      2*(𝔞 C)^2*𝔞 W*sl (unit_positive (Γ := Γ) a)
  have localBudget : Γ ⊢[PRAAx] le K w := by
    have read : w = enlargement a s R c C K b := rfl
    rw [read]
    unfold enlargement
    ipra_le 1+𝔞 (unit s)+(20+2*(𝔞 C)^2*𝔞 W+2*𝔞 C*𝔞 V)*𝔞 (unit a)+
      8*𝔞 K*sl (unit_positive (Γ := Γ) a)+7*𝔞 K
  exact .andI (.andI fullMesh early)
    (.andI (le_trans oldTail (le_trans extra later)) (le_trans (le_trans (le_add_left _ _) bound) (le_trans localBudget later)))

#print axioms grid_funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerGaussianGridFunding
