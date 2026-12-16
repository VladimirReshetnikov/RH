import IPRADerivations.Algebra.FiniteSeries.FrobeniusEval
import IPRADerivations.Algebra.FiniteSeries.MonicSubstitution

/-! # An exact root of `f₀` in the tower packet of prime modulus

Take the packet of `monic_substitution` with prime modulus `p` and `Z = 0`:
`F = D·a`, generator `Y`, relation `Y^F = −Low`, so that `X = f₀(Y)` satisfies
`X^D = 0`. For `p^m ≥ D` the element `w = Y^(p^m)` is an exact root of `f₀`
(`frobenius_root`): by `frobenius_eval`, `f₀(w) = f₀(Y)^(p^m) = X^(p^m)`, and
`X^(p^m) = X^D · X^(p^m − D) = 0`. This is the image of the residue generator
in `𝔽_p[Y]/(f₀^D) = k[X]/(X^D)`; no congruence `Y^(p^f) ≡ Y` is used. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- `f₀(Y^(p^m)) = 0` in the packet `𝔽_p[Y]/(f₀(Y)^D)`, for `p^m ≥ D`. -/
theorem frobenius_root (p F N A D a S m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove p F N (scalarImage p F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage p F N A) a ≐ basis p F zero)
    (hm : Γ ⊢[PRAAx] le D (pw p m)) :
    let R := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
    let Y := basis p F one
    Γ ⊢[PRAAx] towerEval p F R S (coeffPower p F R S Y (pw p m)) N (scalarImage p F N A) ≐ coeffZero p F := by
  intro R Y
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw p F) := generator_relation_lt p F _ pos
  have sub := monic_substitution p F N A D a S (coeffZero p F) h2 hF hFD size hA top (scalar_zero_vec p F one)
  have fe := frobenius_eval p F R S Y N A m N hp hF1 hR (le_refl N)
  unfold frobeniusEvalFm at fe
  refine fe.eqSymm.eqTrans ?_
  refine (power_exponent_congr _ _ _ _ _ (eq_add_of_le hm)).eqTrans ?_
  refine (coeff_power_add _ _ _ _ _ _ _ h2 hF1 hR).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ sub (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

#print axioms frobenius_root

end LeanProofs.IPRA.Algebra.FiniteSeries
