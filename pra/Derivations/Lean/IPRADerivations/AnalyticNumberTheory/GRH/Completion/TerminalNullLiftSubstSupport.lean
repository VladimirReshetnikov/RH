import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstHomogeneity

/-! Substitution of a degree-d row only reads degree-d words below the radix limit. -/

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
open TerminalFillingKronecker (substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem support (p F S H M d U N i j : PTm n)
    (h : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (hj : Γ ⊢[PRAAx] lt j (count (expanded p F S H M d U N i))) :
    Γ ⊢[PRAAx] degreeWord d U (exponent (expanded p F S H M d U N i) j) d := by
  have hle := le_congr h.eqSymm (.eqRefl _) (le_refl d)
  have yes := homogeneous_expansion p F S H M d U _ _ hle
  have word := word_at _ _ _ _ j yes hj
  exact .andI word.andE₁ (word.andE₂.eqTrans h)

theorem support_lt (p F S H M d U N i j : PTm n)
    (h : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (hj : Γ ⊢[PRAAx] lt j (count (expanded p F S H M d U N i))) :
    Γ ⊢[PRAAx] lt (exponent (expanded p F S H M d U N i) j) (pw (succ d) U) :=
  MinorSubst.degree_word_bound _ _ _ _ (support p F S H M d U N i j h hj) (le_refl d)

#print axioms support
#print axioms support_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
