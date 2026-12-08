import IPRADerivations.Analysis.Gamma.EulerProducts.Gauss.GaussianGaussEulerFiniteIdentity
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.GaussianGaussPiPowerSquareRoot
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# Gauss multiplication with the two separate half powers

The positive square root of the named integer power of twice pi
provides the first factor independently of the Gamma names. The
second factor is the exponential of (1/2−mz) times the real log of m.
The original cleared Gauss limit agrees with their product times
the original Gamma at mz.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGaussMultiplicationHalfPowers

open_ipra
open GaussianGammaGaussShiftedProduct (source)
open GaussianGammaReciprocalInverse (gammaF)
open GaussianGaussEulerFiniteIdentity (cleared_Gauss_multiplication)
open GaussianGaussMultiplicationCofinalProducts (leftF leftData rightF rightData)
open GaussianGaussMultiplicationCofinalRows (limit_power_regular scaled_regular scaledData)
open GaussianGaussMultiplicationHalfPower (half_regular ratioPowerF ratio_power_regular regroupedCoefficient
  regroupedData regroup)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "PiHalf" => GaussianGaussPiPowerSquareRoot.nameF
local notation "Half" => GaussianGaussMultiplicationHalfPower.halfF

abbrev coefficientF : PR 2 := multiplyF PiHalf ratioPowerF
abbrev normalizedF : PR 2 := multiplyF coefficientF gammaF
def coefficientData (z B N x : PTm n) : PTm n :=
  multiplyData PiHalf ratioPowerF (GaussianGaussPiPowerSquareRoot.nameData N x) (regroupedData z B (succ N))
def normalizedData (z R B N d x : PTm n) : PTm n :=
  multiplyData coefficientF gammaF (coefficientData z B N x) (scaledData z R B (succ N) d)

theorem normalized_right (z R B N a d x : PTm n) (hs : Γ ⊢[PRAAx] source z R B (succ N) a d) :
    Γ ⊢[PRAAx] crossEquivalent rightF normalizedF (rightData z R B (succ N) d) (normalizedData z R B N d x) := by
  let m := succ N
  have hm := hs.andE₁.andE₁
  have hB := hs.andE₂.andE₁.andE₂.andE₁
  dsimp only [rightData, GaussianGaussMultiplicationCofinalProducts.innerData,
    GaussianGaussMultiplicationCofinalProducts.referenceData, normalizedData, coefficientData]
  ipra_name_ring with [limit_power_regular z R B m a d hs, scaled_regular z R B m a d hs,
    GaussianGammaGaussReferenceProduct.name_regular (Γ := Γ) m,
    GaussianGaussPiPowerSquareRoot.name_regular (Γ := Γ) N x,
    half_regular m hm,
    ratio_power_regular (regroupedCoefficient z B m) m hm,
    GaussianGaussPiPowerSquareRoot.reference_cross (Γ := Γ) N x,
    regroup z R B m hm hB hs.andE₁.andE₂]

theorem normalized_multiplication (z R B N a d x : PTm n) (hs : Γ ⊢[PRAAx] source z R B (succ N) a d) :
    Γ ⊢[PRAAx] crossEquivalent leftF normalizedF (leftData z R B (succ N) d) (normalizedData z R B N d x) :=
  cross_trans _ _ _ _ _ _ (cleared_Gauss_multiplication z R B (succ N) a d hs) (normalized_right z R B N a d x hs)

theorem actual_Gauss_multiplication_separate_half_powers_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (source (var 0) (var 1) (var 2) (succ (var 3)) (var 4) (var 5) ⟶ crossEquivalent leftF normalizedF
      (leftData (var 0) (var 1) (var 2) (succ (var 3)) (var 5))
      (normalizedData (var 0) (var 1) (var 2) (var 3) (var 5) (var 6))) :=
  closeUniv 7 (.impI (normalized_multiplication _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianGaussMultiplicationHalfPowers
