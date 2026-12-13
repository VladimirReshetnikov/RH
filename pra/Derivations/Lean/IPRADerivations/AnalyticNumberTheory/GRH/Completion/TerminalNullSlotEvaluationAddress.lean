import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationValue

/-! When the degrees fit the radix, adding the occupied addresses multiplies the terms. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem term_congr (p F S H X b N : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] term p F S H X b N i ≐ term p F S H X b N j := by
  ipra_rw [h] using [subst_term]

theorem addresses (p F S H X T N A B e f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (he : Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ e)
    (hf : Γ ⊢[PRAAx] substitutedExponent B (succ T) N ≐ f)
    (bound : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) T) :
    let m := term p F S H X (succ T) N
    Γ ⊢[PRAAx] m (e+f) ≐ liftMul p F S H (m e) (m f) := by
  intro m
  refine (term_congr _ _ _ _ _ _ _ (congrAdd he hf).eqSymm).eqTrans ?_
  refine Prf.eqTrans ?_ (product_congr _ _ _
    (term_congr _ _ _ _ _ _ _ he) (term_congr _ _ _ _ _ _ _ hf))
  refine paired p F S H X _ _ _ _ hp hF ?_
  ipra_enter [hi] with [bound] using [subst_degreeCounts,totalDegree,substitutedExponent,subst_pairT]
  exact (degree_counts_at _ _ _ _ hi).eqTrans ((digit_of_exponent_sum _ _ _ _ _ bound hi).eqTrans
    (congrAdd (degree_counts_at _ _ _ _ hi) (degree_counts_at _ _ _ _ hi)).eqSymm)

#print axioms term_congr
#print axioms addresses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
