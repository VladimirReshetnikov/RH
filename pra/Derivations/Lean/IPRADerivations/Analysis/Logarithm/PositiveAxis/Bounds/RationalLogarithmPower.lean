import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCyclicLogarithm
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Signed logarithmic bounds under rational powers and majorants

The numerator and denominator of the power are read after normalization.
The comparison with an absolute value is valid for either sign of the
majorized scalar, provided it is nonzero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (rationalLE denominator_positive transitive)
open RationalArithmetic (multiply)
open RationalPrimeValuation (nonzero value_power)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf denominatorOf)
open private cap from IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y c D k : PTm n} {a b : ZT n}

theorem under_scalar_power (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a) :
    let q := RationalScalarPowerGaussianEmbedding.power x k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat k*a) :=
  rational_under _ _ _ _ _ (value_power two x k prime_two hx.andE₁.andE₁).andE₁
    (cap x k) (power k hd hx)

theorem under_abs_le (nz : Γ ⊢[PRAAx] nonzero c)
    (bound : Γ ⊢[PRAAx] rationalLE (scalarAbs c) x)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) D a := by
  have h := comparison_to_cleared _ _ _ _ _ _
    (scalar_abs_represents _ _ _ (represents_self c))
    (scalar_abs_represents _ _ _ (represents_self x)) (transitive bound (le_abs x))
  exact under_mono (.andI nz (denominator_positive c)) hx (le_congr (mul_comm _ _) (mul_comm _ _) h)

theorem under_power_majorant (hd : Γ ⊢[PRAAx] le one D) (nz : Γ ⊢[PRAAx] nonzero c)
    (bound : Γ ⊢[PRAAx] rationalLE (scalarAbs c) (RationalScalarPowerGaussianEmbedding.power x k))
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (hy : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D b) :
    let q := multiply c (RationalScalarPowerGaussianEmbedding.power y k)
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat k*(a+b)) := by
  have h := under_abs_le nz bound (under_scalar_power k hd hx)
  refine under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
    (under_multiply hd h (under_scalar_power k hd hy))
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_add]
  ring

#print axioms under_scalar_power
#print axioms under_abs_le
#print axioms under_power_majorant

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
