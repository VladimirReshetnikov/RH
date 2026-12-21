import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalCommonDenominator
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-! # Denominators of powers of squared Gaussian norms

If a positive common denominator clears both coordinates, its square
clears the squared norm. Taking powers preserves this divisibility,
including for exponent zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNormPowerDenominator

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GaussianRationalCommonDenominator (hasDen represents_at)
open GaussianRationalMetric (qnormSq qnormSq_represents)
open RationalScalarPowerGaussianEmbedding (power power_denominator_dvd)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_power_denominator_dvd (q E S : PTm n)
    (positive : Γ ⊢[PRAAx] le one E) (den : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] dvd (denominatorOf (power (qnormSq q) S)) (pw (E * E) S) :=
  power_denominator_dvd (qnormSq q) _ (E * E) S
    (qnormSq_represents q _ E positive (represents_at q E den))

theorem norm_power_denominator_cutoff (q E S : PTm n)
    (positive : Γ ⊢[PRAAx] le one E) (den : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] lt (denominatorOf (power (qnormSq q) S)) (succ (pw (E * E) S)) :=
  Order.lt_succ_of_le (dvd_le' (Common.pos_of_one_le (RationalNormalForm.denominator_positive _))
    (norm_power_denominator_dvd q E S positive den)
    (Common.pos_of_one_le (pw_one_le (Common.one_le_mul _ _ positive positive) S)))

#print axioms norm_power_denominator_dvd
#print axioms norm_power_denominator_cutoff

end LeanProofs.IPRA.Analysis.GaussianNormPowerDenominator
