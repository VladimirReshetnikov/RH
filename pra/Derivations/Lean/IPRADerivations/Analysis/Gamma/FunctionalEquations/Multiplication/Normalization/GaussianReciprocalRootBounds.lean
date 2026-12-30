import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.Normalization.GaussianNamedQuarterPower
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialInverseSamples
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedApartnessTransport
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Identities.GaussianNamedProductRoot

/-! # Lower bounds for reciprocal half and quarter powers

Each reciprocal power agrees with an exponential of a real multiple
of log(1/m). Transfer the lower bound obtained from the exponential
of the opposite argument, keeping the nonnegative sampling programs. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianReciprocalRootBounds

open_ipra

open GaussianGaussMultiplicationHalfPower
open private apart from IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialInverseSamples
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open GaussianNamedProductRoot (root)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height (c m : PTm n) :=
  let x := exponentData c m
  succ (GaussianExponentialInverseSamples.height exponentF (GaussianNameBounds.U exponentF x) x)

theorem power_apart (f : PR 2) (c m x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] crossEquivalent f ratioPowerF x (ratioPowerData c m)) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart f (height c m) x :=
  GaussianNamedApartnessTransport.transport ratioPowerF f _ _ x
    (apart _ _ _ (exponential_input _ _ (exponent_regular c m hm))) (cross_symm _ _ _ _ eq)

theorem half (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] root GaussianGaussMultiplicationHalfPower.halfF GaussianGammaCanonicalExponent.constantF
      (height halfCoefficient m) (halfData m) (GaussianPositiveRationalLogarithm.fraction one m) :=
  .andI (half_regular m hm) (.andI
    (power_apart _ _ _ _ hm (half_exponential m hm)) (half_square m hm))

theorem quarter (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] root GaussianNamedQuarterPower.nameF GaussianGaussMultiplicationHalfPower.halfF
      (height quarterCoefficient m) (GaussianNamedQuarterPower.data m) (halfData m) :=
  .andI (GaussianNamedQuarterPower.regular m hm) (.andI
    (power_apart _ _ _ _ hm (GaussianNamedQuarterPower.exponential m hm)) (GaussianNamedQuarterPower.square m hm))

#print axioms power_apart
#print axioms half
#print axioms quarter

end LeanProofs.IPRA.Analysis.GaussianReciprocalRootBounds
