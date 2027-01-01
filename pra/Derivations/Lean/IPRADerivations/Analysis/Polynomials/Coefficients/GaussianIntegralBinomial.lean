import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicCompanion

/-! # Integral monomials and differences of powers

Use the same coefficient buffers as the polynomial minors. A degree
bound is needed only for evaluation. At equal exponents the difference
still occupies the full buffer of length L + 1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianIntegralBinomial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (subCoefficients subst_subCoefficients sub_lookup)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicCompanion (sub_length difference_evaluation)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qsub_congr)
open SourceCoefficientReductionIntegerReading (integral_congr integral_add integral_negative)
open SourceCoefficientReductionIntegralCoefficients
  (integral_delta prefixIntegral subst_prefixIntegral prefix_integral_at)
open private TerminalFillingPolynomialMinor.monomial TerminalFillingPolynomialMinor.monomial_at
  TerminalFillingPolynomialMinor.monomial_value from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialMinor

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monomial (e L : PTm n) := TerminalFillingPolynomialMinor.monomial e L

def difference (e f L : PTm n) := subCoefficients (monomial e L) (monomial f L) (succ L)

ipra_subst monomial [TerminalFillingPolynomialMinor.subst_monomial]
ipra_subst difference [subst_subCoefficients,subst_monomial]

theorem monomial_length (e L : PTm n) : Γ ⊢[PRAAx] length (monomial e L) ≐ succ L :=
  sequence_length _ _ _

theorem difference_length (e f L : PTm n) : Γ ⊢[PRAAx] length (difference e f L) ≐ succ L :=
  sub_length _ _ _

theorem monomial_integral (e L : PTm n) : Γ ⊢[PRAAx] prefixIntegral (monomial e L) L := by
  unfold prefixIntegral
  ipra_enter [hi] using [subst_monomial]
  have bound := Order.le_of_lt_succ hi
  exact integral_congr ((exponent_inside _ _ _ bound).eqTrans
    (TerminalFillingPolynomialMinor.monomial_at _ _ _ bound)).eqSymm (integral_delta _ _)

theorem sub_prefix_integral (A B L : PTm n)
    (ha : Γ ⊢[PRAAx] prefixIntegral A L) (hb : Γ ⊢[PRAAx] prefixIntegral B L) :
    Γ ⊢[PRAAx] prefixIntegral (subCoefficients A B (succ L)) L := by
  unfold prefixIntegral
  ipra_enter [hi] with [ha,hb] using [subst_prefixIntegral,subst_subCoefficients]
  have bound := Order.le_of_lt_succ hi
  refine integral_congr ((exponent_inside _ _ _ bound).eqTrans
    (sub_lookup _ _ _ _ (Order.lt_succ_of_le (Common.monus_le_self _ _)))).eqSymm ?_
  exact integral_add _ _
    (integral_congr (exponent_inside _ _ _ bound) (prefix_integral_at _ _ _ ha hi))
    (integral_negative _
      (integral_congr (exponent_inside _ _ _ bound) (prefix_integral_at _ _ _ hb hi)))

theorem difference_integral (e f L : PTm n) : Γ ⊢[PRAAx] prefixIntegral (difference e f L) L :=
  sub_prefix_integral _ _ _ (monomial_integral _ _) (monomial_integral _ _)

theorem monomial_value (z : PTm n) {e L : PTm n} (he : Γ ⊢[PRAAx] le e L) :
    Γ ⊢[PRAAx] evaluate (monomial e L) z ≐ power z e :=
  TerminalFillingPolynomialMinor.monomial_value e L z he

theorem difference_value (z : PTm n) {e f L : PTm n}
    (he : Γ ⊢[PRAAx] le e L) (hf : Γ ⊢[PRAAx] le f L) :
    Γ ⊢[PRAAx] evaluate (difference e f L) z ≐ qsub (power z e) (power z f) :=
  (difference_evaluation _ _ _ z (monomial_length e L) (monomial_length f L)).eqTrans
    (qsub_congr (monomial_value z he) (monomial_value z hf))

#print axioms subst_monomial
#print axioms subst_difference
#print axioms monomial_length
#print axioms difference_length
#print axioms monomial_integral
#print axioms sub_prefix_integral
#print axioms difference_integral
#print axioms monomial_value
#print axioms difference_value

end LeanProofs.IPRA.Analysis.GaussianIntegralBinomial
