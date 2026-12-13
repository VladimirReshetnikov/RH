import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationConvolution

/-! Read the rows of the convolution grid from the coefficients of the formal product. -/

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

theorem conv_row (p F S H X b N P Q d k l e : PTm n)
    (he : Γ ⊢[PRAAx] le e (d+k)) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] inst2 (oB convGrid) e (pairT (succ (d+k)) (convData p F S H X b N P Q d k l)) ≐
      entry (term p F S H X b N e) l *
        ap2 (sumF liftConvolutionBody) (succ e) (liftConvolutionData q P Q d k e) := by
  intro q
  refine (oB_at _ _ _ _).eqTrans ?_
  refine (trim _ _ (succ e) _ (Order.lt_succ_of_le he) ?_).eqTrans ?_
  · ipra_enter [hi] using [subst_convData]
    exact (row_read _ _ _ _).eqTrans ((conv_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (low _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi))
  · refine times_sum _ _ _ _ _ _ ?_
    dsimp only [q]
    ipra_enter [hi] using [subst_convData,subst_liftConvolutionData,subst_entry,subst_term]
    refine (row_read _ _ _ _).eqTrans ((conv_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
    refine (inside _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Common.le_of_lt_succ hi)).eqTrans ?_
    exact (mul_comm _ _).eqTrans (congrMul (.eqRefl _) (lift_convolution_body_at _ _ _ _ _ _ _).eqSymm)

theorem conv_rows (p F S H X b N P Q d k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (hP : Γ ⊢[PRAAx] prefixIntegral P d) (hQ : Γ ⊢[PRAAx] prefixIntegral Q k) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (value p F S H X b N (product P Q d k) (d+k)) l ≐
      rem (ap2 (sumF (oB convGrid)) (succ (d+k))
        (pairT (succ (d+k)) (convData p F S H X b N P Q d k l))) q := by
  intro q
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hq) ?_
  ipra_enter [he] with [hq,hP,hQ] using [subst_prefixIntegral,subst_convData,subst_data,subst_product]
  refine (congrAp2 remF (coord _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF
    (conv_row _ _ _ _ _ _ _ _ _ _ _ _ _ (Common.le_of_lt_succ he)).eqSymm (.eqRefl _))
  exact (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans (rem_mul_congr (Common.pos_of_one_le hq)
    (.eqRefl _) (lift_product_coefficient _ _ _ _ _ _ hq hP hQ))

#print axioms conv_row
#print axioms conv_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
