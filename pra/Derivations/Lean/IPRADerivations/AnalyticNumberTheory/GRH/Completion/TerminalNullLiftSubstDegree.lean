import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree

/-! Uniform bounds apply even to indices of missing coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem expansion_bound (p F S H M d U A N : PTm n) :
    Γ ⊢[PRAAx] bounded (expansion p F S H M d U A N) (pw (succ d) U * totalDegree A N) := by
  ipra_induct N using [subst_bounded,subst_expansion,totalDegree]
  · ipra_rw [expansion_zero,degree_zero,mul_zero] using [subst_bounded]
    exact initial_bound _ _ _ _
  · ipra_step [ih] using [subst_bounded,subst_expansion,totalDegree]
    ipra_scope i sh Δ shifting [p,F,S,H,M,d,U,A]
    have last := power_bound p' F' S' H' _ (entry A' i) _ (linear_bound (Γ := Δ) M' d' U' i)
    ipra_rw [expansion_succ,degree_succ] using [subst_bounded]
    refine bound_increase _ _ _ (product_bound _ _ _ _ _ _ _ _ ih last) ?_
    exact le_congr (.eqRefl _) (mul_add _ _ _).eqSymm (le_refl _)

theorem digit_total_bound (d N A : PTm n) (h : Γ ⊢[PRAAx] labelRange A N (succ d)) :
    Γ ⊢[PRAAx] le (totalDegree A N) (d*N) := by
  ipra_induct_upto N using [totalDegree]
  · ipra_rw [degree_zero,mul_zero]
    exact le_refl _
  · ipra_step [ih,hi] using [totalDegree]
    have low := Order.le_of_lt_succ (h.allOpen.wk.wk.impE hi)
    ipra_rw [degree_succ,mul_succ]
    exact Common.add_le_add ih low

theorem uniform (p F S H M d U i N : PTm n) :
    Γ ⊢[PRAAx] bounded (expansion p F S H M d U (degreeCounts (succ d) i N) N)
      (pw (succ d) U * d * N) := by
  have h := digit_total_bound d N _ (degree_digit_range (Γ := Γ) _ _ i (Common.one_le_succ d))
  exact bound_increase _ _ _ (expansion_bound _ _ _ _ _ _ _ _ _)
    (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left _ h))

#print axioms expansion_bound
#print axioms digit_total_bound
#print axioms uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
