import IPRADerivations.Algebra.FiniteSeries.InverseScalarAction
import IPRADerivations.Algebra.FiniteSeries.RationalRootFold
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueWeight

/-! # Dividing a scaled rational entry by a unit -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (cleared_residue_unweight scalarResidue)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_entry_divide {p k F R S X i x a : PTm n} (b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b))
    (h : Γ ⊢[PRAAx] scaledEntry p k F R S X i x a) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (unitWeight x b)
      (coeffScale (pw p k) F (primePowerInverse p k b) a) := by
  let q := pw p k
  let c := scalarResidue p k (multiply (natCode (pw p i)) (unitWeight x b))
  let Z := coeffPower q F R S X i
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have inv := (congrAp2 remF (mul_comm b _) (.eqRefl q)).eqTrans (prime_power_inverse p k b hp hk unit)
  have paid := cleared_residue_unweight p k i x b hp hb unit h.andE₁
  have e : Γ ⊢[PRAAx] coeffScale q F b (coeffScale q F c Z) ≐ a := by
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [mul_comm b c] using [subst_coeffScale]
    exact (coeff_scale_residue _ _ _ _ _ pos paid.andE₂).eqTrans h.andE₂.eqSymm
  refine .andI paid.andE₁ ((scalar_right_congr _ _ _ e.eqSymm).eqTrans ?_)
  refine (coeff_inverse_scale _ _ _ _ _ pos inv).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [one_mul c] using [subst_coeffScale]

#print axioms scaled_entry_divide

end LeanProofs.IPRA.Algebra.FiniteSeries
