import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationConvRows

/-! An occupied convolution column is a monomial times the second evaluation, scaled by the first coefficient. -/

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

theorem column_exact (p F S H X b N P Q d k l i : PTm n) (hi : Γ ⊢[PRAAx] le i d)
    (h : Γ ⊢[PRAAx] compatible p F S H X b N P Q d k i) :
    let A := term p F S H X b N i
    Γ ⊢[PRAAx] inst2 (pB convGrid) i (pairT (succ (d+k)) (convData p F S H X b N P Q d k l)) ≐
      integerLift (pw p (succ H)) (exponentCoefficient P d i) *
        ap2 (sumF (coordinateBody mulWeight mulVector)) (succ k)
          (pairT (mulParams p F S H X b N Q k A) l) := by
  intro A
  have bound : Γ ⊢[PRAAx] le (i + succ k) (succ (d+k)) := by ipra_le sl hi
  refine (pB_at _ _ _ _).eqTrans ((window _ _ i (succ k) _ bound ?_ ?_).eqTrans ?_)
  · ipra_enter [he] using [subst_convData]
    exact (col_read _ _ _ _).eqTrans ((conv_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (low _ _ _ _ _ _ _ _ _ _ _ _ _ _ he))
  · ipra_enter [he] using [subst_convData]
    exact (col_read _ _ _ _).eqTrans ((conv_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (high _ _ _ _ _ _ _ _ _ _ _ _ _ _ he))
  · refine times_sum _ _ _ _ _ _ ?_
    dsimp only [A]
    ipra_enter [hj] using [subst_convData,subst_mulParams,subst_term,subst_integerLift,subst_exponentCoefficient]
    exact (inst2_offB_pair _ _ _ _).eqTrans ((col_read _ _ _ _).eqTrans
      ((conv_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
        (shifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h.allOpen.wk.impE hj))))

theorem column_at (p F S H X b N P Q d k l i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hl : Γ ⊢[PRAAx] lt l F) (hi : Γ ⊢[PRAAx] le i d)
    (h : Γ ⊢[PRAAx] compatible p F S H X b N P Q d k i) :
    let q := pw p (succ H)
    let B := value p F S H X b N Q k
    Γ ⊢[PRAAx] rem (inst2 (pB convGrid) i (pairT (succ (d+k)) (convData p F S H X b N P Q d k l))) q ≐
      rem (inst2 (coordinateBody mulWeight mulVector) i (pairT (mulParams p F S H X b N P d B) l)) q := by
  intro q B
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  let A := term p F S H X b N i
  have v := (entry_congr ((lift_comm p F S H B A hp hF).eqTrans
    (mul_value p F S H X b N Q k A hp hF)) (.eqRefl l)).eqTrans
      (weighted_vector_at _ _ _ _ _ _ _ hl)
  refine (congrAp2 remF (column_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hi h) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (mul_coord p F S H X b N P d B i l).eqSymm (.eqRefl _))
  exact rem_mul_congr pos (.eqRefl _) ((congrAp2 remF v (.eqRefl _)).eqTrans (rem_rem' _ pos)).eqSymm

#print axioms column_exact
#print axioms column_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
