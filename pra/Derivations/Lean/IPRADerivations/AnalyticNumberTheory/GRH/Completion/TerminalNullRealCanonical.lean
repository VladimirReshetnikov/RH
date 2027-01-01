import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealFilling

/-! Recover the literal Gaussian code at each degree: its first
component is the signed numerator normalized at denominator one,
and its second component is rational zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalGaussianEmbedding (scalarZero canonical_axis_roundtrip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realInteger_denominator (q : PTm n) (h : Γ ⊢[PRAAx] realInteger q) :
    Γ ⊢[PRAAx] denominatorOf (fstT q) ≐ one := by
  have step := mul_le_mul_left (denominatorOf (fstT q)) (denominator_positive (Γ := Γ) (sndT q))
  exact le_antisymm (le_congr (by ipra_ring) h.andE₁ step) (denominator_positive _)

theorem realInteger_code (q : PTm n) (h : Γ ⊢[PRAAx] realInteger q)
    (hc : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] q ≐ pairT (normalize (numeratorOf (fstT q)) one) scalarZero := by
  refine (canonical_axis_roundtrip q hc h.andE₂).eqSymm.eqTrans (congrPairT ?_ (.eqRefl _))
  unfold RationalArithmetic.recode
  ipra_rw [realInteger_denominator q h] using [subst_normalize]

theorem filling_coefficient_code (F b d e : PTm n) :
    let q := exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e
    Γ ⊢[PRAAx] q ≐ pairT (normalize (numeratorOf (fstT q)) one) scalarZero :=
  realInteger_code _ (realInteger_coefficient F b d e) (filling_coefficient_canonical F b d e)

#print axioms realInteger_denominator
#print axioms realInteger_code
#print axioms filling_coefficient_code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
