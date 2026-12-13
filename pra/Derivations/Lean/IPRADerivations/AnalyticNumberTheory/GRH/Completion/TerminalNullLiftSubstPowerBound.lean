import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPower

/-! Control the exponents throughout the power recursion. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem initial_bound (p F S H : PTm n) : Γ ⊢[PRAAx] bounded (initial p F S H) zero := by
  refine bound_of _ _ ?_
  ipra_enter [hi] using [subst_initial,subst_exponent,subst_count]
  ipra_scope i sh Δ shifting [p,F,S,H]
  have c : Δ ⊢[PRAAx] count (initial p' F' S' H') ≐ succ zero := count_make _ _ _
  have z := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) c hi)) (zero_le i)
  have e := (congrFst (initial_term (Γ := Δ) p' F' S' H')).eqTrans (fst_pair _ _)
  ipra_rw [z] using [subst_exponent]
  exact le_congr e.eqSymm (.eqRefl _) (le_refl _)

theorem power_bound (p F S H P k R : PTm n) (h : Γ ⊢[PRAAx] bounded P R) :
    Γ ⊢[PRAAx] bounded (power p F S H P k) (R*k) := by
  ipra_induct k using [subst_bounded,subst_power]
  · ipra_rw [power_zero,mul_zero] using [subst_bounded]
    exact initial_bound _ _ _ _
  · ipra_step [ih] with [h] using [subst_power,subst_bounded]
    ipra_rw [power_succ,mul_succ] using [subst_bounded]
    exact product_bound _ _ _ _ _ _ _ _ ih h

#print axioms initial_bound
#print axioms power_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
