import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.Limits.GaussianGaussMultiplicationCofinalProducts
import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.ReferenceProduct.GaussianGammaGaussPositiveReference
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The positive-normalized right-hand side of Gauss multiplication

With (m=N+1), the original cleared right-hand side has multiplier
(m^{1-mz}sqrt{(2pi)^N/m}). The root is the checked positive real
name, and the complex power uses the original positive-base logarithm.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGaussMultiplicationNormalization

open_ipra
open GaussianGaussMultiplicationCofinalProducts (leftF leftData rightF rightData)
open GaussianGaussMultiplicationCofinalRows (scaledData scaled_regular limit_power_regular)
open GaussianGaussMultiplicationPowerRate (powerF)
open GaussianGaussMultiplicationPowerPerturbation (limitData)
open GaussianGammaGaussShiftedProduct (source)
open GaussianGammaReciprocalInverse (gammaF)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "S" => GaussianGammaGaussPositiveReference.nameF

def normalizerF : PR 2 := multiplyF powerF S
def normalizerData (z R B N x : PTm n) : PTm n :=
  multiplyData powerF S (limitData z R B (succ N)) (GaussianGammaGaussPositiveReference.nameData N x)
def normalizedF : PR 2 := multiplyF normalizerF gammaF
def normalizedData (z R B N d x : PTm n) : PTm n :=
  multiplyData normalizerF gammaF (normalizerData z R B N x) (scaledData z R B (succ N) d)

theorem normalized_right (z R B N a d x : PTm n) (hs : Γ ⊢[PRAAx] source z R B (succ N) a d) :
    Γ ⊢[PRAAx] crossEquivalent rightF normalizedF (rightData z R B (succ N) d) (normalizedData z R B N d x) := by
  let m := succ N
  dsimp only [rightData, GaussianGaussMultiplicationCofinalProducts.innerData,
    GaussianGaussMultiplicationCofinalProducts.referenceData,
    normalizedF, normalizedData, normalizerF, normalizerData]
  ipra_name_ring with [limit_power_regular z R B m a d hs, scaled_regular z R B m a d hs,
    GaussianGammaGaussReferenceProduct.name_regular (Γ := Γ) m,
    GaussianGammaGaussPositiveReference.name_regular (Γ := Γ) N x,
    GaussianGammaGaussPositiveReference.original_cross (Γ := Γ) N x]

theorem normalize_Gauss (z R B N a d x : PTm n) (hs : Γ ⊢[PRAAx] source z R B (succ N) a d)
    (hM4 : Γ ⊢[PRAAx] crossEquivalent leftF rightF (leftData z R B (succ N) d) (rightData z R B (succ N) d)) :
    Γ ⊢[PRAAx] crossEquivalent leftF normalizedF (leftData z R B (succ N) d) (normalizedData z R B N d x) :=
  cross_trans _ _ _ _ _ _ hM4 (normalized_right z R B N a d x hs)

theorem actual_Gauss_normalized_right_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (source (var 0) (var 1) (var 2) (succ (var 3)) (var 4) (var 5) ⟶
        crossEquivalent rightF normalizedF (rightData (var 0) (var 1) (var 2) (succ (var 3)) (var 5))
          (normalizedData (var 0) (var 1) (var 2) (var 3) (var 5) (var 6))) :=
  closeUniv 7 (.impI (normalized_right _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianGaussMultiplicationNormalization
