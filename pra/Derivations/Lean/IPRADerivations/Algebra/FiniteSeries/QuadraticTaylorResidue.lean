import IPRADerivations.Algebra.FiniteSeries.RationalRootSeries
import IPRADerivations.Algebra.FiniteSeries.LogWeightRows
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticResidues

/-! # Read a quadratic Taylor coefficient in a modular algebra

The cleared coefficient is integral at p. Its natural Taylor sum
and its canonical residue give the same scalar action on X^m. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility
open RationalQuadraticExponential (taylorSum subst_taylorSum taylor_agreement)
open RationalDeterminantPrimeIntegral (integral)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticTaylorAt (p k F R S X m A h : PTm n) :=
  let q := pw p k
  coeffScale q F (taylorSum p k m A h) (coeffPower q F R S X m)
omit [Coefficients] in
ipra_subst quadraticTaylorAt [pw,subst_coeffScale,subst_taylorSum,subst_coeffPower]

theorem taylor_rational_at [ModularCoefficients] (p k F R S X m A h y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] y ≐ RationalQuadraticExponential.coefficient p m A h) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p m)) y) ⋏
      quadraticTaylorAt p k F R S X m A h ≐ scaledRationalAt p k F R S X m y := by
  have u := taylor_agreement p k m A h y hp e
  have r := scalar_residue p k _ hp u.andE₁
  have eq := residues hp (q_agree_embed hp (agree_chain hp (reverse_agreement hp u.andE₂) r))
  exact .andI u.andE₁ (coeff_scale_residue _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) eq)

#print axioms taylor_rational_at

end LeanProofs.IPRA.Algebra.FiniteSeries
