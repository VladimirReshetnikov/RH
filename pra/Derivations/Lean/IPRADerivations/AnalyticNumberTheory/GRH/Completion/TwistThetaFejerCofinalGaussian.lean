import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCesaro
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCofinalSeam
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalModels

/-! On a single funded schedule the literal Gaussian seam approaches
the Cesàro average of the literal reciprocal Gaussian Fourier prefixes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalGaussian

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootConjugateComplement (innerProductBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (weight)
open TwistThetaFejerCesaro (prefixBody cesaro_prefixes)
open TwistThetaFejerCofinalInputs (head collar modes accuracy phase_funded gaussian_pair_funded)
open TwistThetaFejerCofinalSeam (gaussianGrid resolution phaseClock phaseInputAt scheduledSeam scheduledConvolution scheduled_seam)
open TwistThetaFejerGaussianGridFunding (grid_funded)
open TwistThetaFejerPairAssembly (convolution_models)
open TwistThetaPeriodizedCofinalModels (body scheduledData coefficient_models)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def gaussianCesaro (t c d x : PTm n) : PTm n :=
  let J := modes t c d
  qmul (weight one one J) (sum (prefixBody body) J (scheduledData (accuracy t c d) J c d x))

/-- The actual seam and Cesàro average are within ten dyadic units,
using the same phase input in both the seam and pair computations. -/
theorem cofinal_gaussian_cesaro (t c d x y : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] distanceBounded (scheduledSeam t c d x) (gaussianCesaro t c d x) (num 10) (unit t) := by
  let J := modes t c d
  let a := accuracy t c d
  let N := head t d
  let H := collar t c d
  let g := gaussianGrid t c d x
  let P := resolution t c d x
  let K := g.height
  let q := g.clock
  let s := phaseClock t c d x
  let p := phaseInputAt t c d x
  let earlier := TwistThetaPeriodizedCofinalFourier.phaseClock a J c d
  let z := scheduledData a J c d x
  let L := (num 4*K)*innerProductBudget
  let V := unit s
  let U := unit a
  let T := unit t
  have lower := grid_funded t c d x hd
  have hJ : Γ ⊢[PRAAx] le one J := Common.one_le_succ _
  have size : Γ ⊢[PRAAx] le J P := lower.andE₁.andE₁
  have hP := le_trans hJ size
  have hU := unit_positive (Γ := Γ) a
  have hV := unit_positive (Γ := Γ) s
  have hT := unit_positive (Γ := Γ) t
  have arguments := phase_funded (Γ := Γ) t P J K N d H earlier
  have models := coefficient_models p a J c d x y hJ hc hd hP arguments.andE₂.andE₂.andE₁
  have pairDistance := convolution_models body p q s c d P J K z (num 9) U
    hP hJ hd size arguments.andE₁.andE₁ hU models
  have phasePay : Γ ⊢[PRAAx] le (J*L*T) V :=
    arguments.andE₂.andE₂.andE₂.andE₂
  have modelPay : Γ ⊢[PRAAx] le (num 9*J*T) U := gaussian_pair_funded t c d
  have payment : Γ ⊢[PRAAx] le (J*(L*U+num 9*V)*T) (two*(V*U)) := by
    ipra_le 𝔞 U*sl phasePay+𝔞 V*sl modelPay
  have pair := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hV hU) hT payment pairDistance
  have exactMean := cesaro_prefixes body J z hJ
  have first := distance_symmetric _ _ _ _ hT (scheduled_seam t c d x hc hd)
  have second := distance_congr (.eqRefl _) exactMean (.eqRefl _) (.eqRefl _) pair
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hT first second)

#print axioms cofinal_gaussian_cesaro

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalGaussian
