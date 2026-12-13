import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstWeights

/-! Only the factors at degree-d words matter in a live row. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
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
open TerminalFillingKronecker (substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem homogeneous_expanded (p F S H M d U N i : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d) :
    Γ ⊢[PRAAx] homogeneous d U (expanded p F S H M d U N i) d := by
  refine homogeneous_of _ _ _ _ ?_
  ipra_enter [hj] with [degree] using [subst_expanded,subst_count,subst_degreeWord,subst_exponent,
    totalDegree,subst_degreeCounts]
  exact support _ _ _ _ _ _ _ _ _ _ degree hj

theorem pulled_as {Δ : List (Fm PTm 1)} (p F S H M d U N i k J : PTm 1) (A w : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p)
    (degree : Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (weights : Δ ⊢[PRAAx] agrees (VectorJet.factors A p k J) w (pw p k) d U (var 0)) :
    Δ ⊢[PRAAx] pulled p F S H M d U N i k J A ≐
      action w (pw p k) F (expanded p F S H M d U N i) (var 0) :=
  weighted_action _ _ _ _ _ _ _ _ (Common.pos_pw (Common.pos_of_two_le hp.andE₁) k)
    (homogeneous_expanded p F S H M d U N i degree) weights

#print axioms homogeneous_expanded
#print axioms pulled_as

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
