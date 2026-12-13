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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero canonical canonical_congr)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical)
open GaussianRationalFiniteSum (sum_canonical subst_sum)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon
  subst_fillingPolynomial subst_fillingHorizon empty_filling_horizon filling_coefficient_succ)
open private fold_zero from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
open GaussianRationalHorner (subst_canonical)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalGaussianEmbedding (scalarZero canonical_axis_roundtrip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_coefficient_canonical (F b d e : PTm n) :
    Γ ⊢[PRAAx] canonical (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e) := by
  ipra_cases (lt_or_le (fillingHorizon F b d) e) as [large,small]
  · exact canonical_congr (exponent_outside _ _ _ large) qzero_canonical
  ipra_cases (zero_or_succ d) as [base,step] with [small]
  · ipra_rw [base] at small using [subst_fillingHorizon]
    ipra_rw [base] using [subst_canonical,subst_exponentCoefficient,subst_fillingPolynomial,subst_fillingHorizon]
    exact canonical_congr ((exponent_inside _ _ _ small).eqTrans
      (realInteger_start _ _ _ (Common.monus_le_self _ _))) qone_canonical
  · ipra_rw [step] at small using [subst_fillingHorizon]
    ipra_rw [step] using [subst_canonical,subst_exponentCoefficient,subst_fillingPolynomial,subst_fillingHorizon]
    exact canonical_congr (filling_coefficient_succ _ _ _ _ small) (sum_canonical _ _ _)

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

#print axioms filling_coefficient_canonical
#print axioms realInteger_denominator
#print axioms realInteger_code
#print axioms filling_coefficient_code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
