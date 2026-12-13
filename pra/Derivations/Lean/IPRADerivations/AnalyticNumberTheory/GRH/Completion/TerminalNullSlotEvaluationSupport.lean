import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationConvolution

/-! Control the two upper edges of the triangular convolution grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (monomial subst_monomial monomial_zero monomial_succ factor factor_at params subst_params)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum labelRange subst_labelRange)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at weightedCoordinate)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral filling_prefix_integral)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalHorner (qzero subst_qzero)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_read (q A : PTm n) (h : Γ ⊢[PRAAx] A ≐ qzero) :
    Γ ⊢[PRAAx] integerLift q A ≐ zero := by
  ipra_rw [h] using [subst_integerLift]
  exact integer_lift_zero _

theorem beyond (p F S H X b N P Q d k l e i : PTm n) (h : Γ ⊢[PRAAx] lt d i) :
    Γ ⊢[PRAAx] cell p F S H X b N P Q d k l e i ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_right (mul_eq_zero_of_left
    (zero_read _ _ (exponent_outside _ _ _ h))))

theorem high (p F S H X b N P Q d k l e i : PTm n) (h : Γ ⊢[PRAAx] le (i + succ k) e) :
    Γ ⊢[PRAAx] cell p F S H X b N P Q d k l e i ≐ zero := by
  have big : Γ ⊢[PRAAx] lt k (monus e i) := by
    change Γ ⊢[PRAAx] le (succ k) (monus e i)
    ipra_le sl h + sl (Common.le_add_monus e i)
  exact mul_eq_zero_of_left (mul_eq_zero_of_right (mul_eq_zero_of_right
    (zero_read _ _ (exponent_outside _ _ _ big))))

theorem inactive_column (p F S H X b N P Q d k l i : PTm n) (h : Γ ⊢[PRAAx] lt d i) :
    Γ ⊢[PRAAx] inst2 (pB convGrid) i (pairT (succ (d+k)) (convData p F S H X b N P Q d k l)) ≐ zero := by
  refine (pB_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [_he] with [h] using [subst_convData]
  exact (col_read _ _ _ _).eqTrans ((conv_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (beyond _ _ _ _ _ _ _ _ _ _ _ _ _ _ h))

#print axioms zero_read
#print axioms beyond
#print axioms high
#print axioms inactive_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
