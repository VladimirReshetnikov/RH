import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstExpansion

/-! Evaluating the expanded list gives the monomial of the lifted linear forms. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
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

theorem eval_expansion (p F S H M d U A N z i : PTm n) (hi : Γ ⊢[PRAAx] le i N)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] eval (pw p (succ H)) F (expansion p F S H M d U A i) z ≐
      monomial p F S H (assignment (pw p (succ H)) F M d U z N) A i := by
  ipra_induct_upto i using [subst_expansion,subst_eval,subst_monomial,subst_assignment]
  · ipra_rw [expansion_zero,monomial_zero] using [subst_eval]
    exact eval_initial _ _ _ _ _ hp
  · ipra_step [ih,hj] with [hp,hF,hi] using [subst_expansion,subst_eval,subst_monomial,subst_assignment,Fermat.subst_prime]
    ipra_scope j sh Δ shifting [p,F,S,H,M,d,U,A,N,z]
    ipra_rw [expansion_succ,monomial_succ] using [subst_eval]
    have h := point_at (pw p' (succ H')) F' M' d' U' z' N' j (lt_of_lt_of_le hj hi)
    have pwid := eval_power p' F' S' H' (linear M' d' U' j) (entry A' j) z' hp hF
    refine (eval_product _ _ _ _ _ _ _ hp hF).eqTrans (product_congr _ _ _ ih ?_)
    ipra_rw [h] using [subst_liftPower]
    exact pwid

#print axioms eval_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
