import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstProduct

/-! A quantifier-free bound on every exponent in a sparse list. -/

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

def excess : PTm 2 := monus (exponent (fstT (var 1)) (var 0)) (sndT (var 1))

def bounded (P R : PTm n) := ap2 (sumF excess) (count P) (pairT P R) ≐ zero
ipra_subst bounded [subst_count]

theorem excess_at (P R i : PTm n) :
    Γ ⊢[PRAAx] inst2 excess i (pairT P R) ≐ monus (exponent P i) R := by
  ipra_eval [excess,subst_exponent]

theorem bound_at (P R i : PTm n) (b : Γ ⊢[PRAAx] bounded P R) (hi : Γ ⊢[PRAAx] lt i (count P)) :
    Γ ⊢[PRAAx] le (exponent P i) R :=
  (excess_at P R i).eqSymm.eqTrans (sum_zero_elim _ b hi)

theorem bound_of (P R : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (count P)) ⟶
      le (exponent (Syn.shift P) (var 0)) (Syn.shift R))) :
    Γ ⊢[PRAAx] bounded P R := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi]
  have step := h.allOpen
  simp only [Syn.shift,subst_count] at step
  exact (excess_at _ _ _).eqTrans (step.wk.impE hi)

theorem bound_increase (P R K : PTm n) (b : Γ ⊢[PRAAx] bounded P R) (h : Γ ⊢[PRAAx] le R K) :
    Γ ⊢[PRAAx] bounded P K := by
  refine bound_of _ _ ?_
  ipra_enter [hi] with [b,h] using [subst_bounded,subst_exponent,subst_count]
  exact le_trans (bound_at _ _ _ b hi) h


theorem product_bound (p F S H P Q R K : PTm n) (b : Γ ⊢[PRAAx] bounded P R)
    (c : Γ ⊢[PRAAx] bounded Q K) : Γ ⊢[PRAAx] bounded (product p F S H P Q) (R + K) := by
  refine bound_of _ _ ?_
  ipra_enter [hi] with [b,c] using [subst_product,subst_bounded,subst_count,subst_exponent]
  ipra_scope i sh Δ shifting [p,F,S,H,P,Q,R,K]
  have hit := lt_congr (.eqRefl _) (product_count p' F' S' H' P' Q') hi
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left
    (le_trans (Common.one_le_succ _) hit))
  have pair := div_mod_at (x := i) pos
  have sel := Division.quo_lt_of_lt_mul pos hit
  have e := product_exponent p' F' S' H' P' Q' _ _ pair.andE₂ sel
  ipra_rw [pair.andE₁,e] using [subst_exponent]
  exact le_congr (.eqRefl _) (add_comm K' R') (Common.add_le_add
    (bound_at _ _ _ c sel) (bound_at _ _ _ b pair.andE₂))

#print axioms product_bound
#print axioms excess_at
#print axioms bound_at
#print axioms bound_of
#print axioms bound_increase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
