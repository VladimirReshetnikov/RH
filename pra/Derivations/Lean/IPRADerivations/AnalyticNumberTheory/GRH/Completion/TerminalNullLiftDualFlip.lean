import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBranch

/-! Reverse the double sum by the balance identity one degree lower. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  scalarVector subst_scalarVector scalar_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries product_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LiftSubst (count subst_count exponent subst_exponent vector subst_vector initial subst_initial
  product subst_product expansion subst_expansion expanded subst_expanded coeff subst_coeff)
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open VectorGrid (read_row read_column)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem branch_reverse (p F S H M L d N U a b i j l k : PTm n)
    (rel : Γ ⊢[PRAAx] adjoint M L N U)
    (wa : Γ ⊢[PRAAx] degreeWord d N a (succ k)) (wb : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (h : Γ ⊢[PRAAx] layer p F S H M L d N U k)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] branch p F S H M d N U a b i j l ≐ branch p F S H L d U N b a j i l := by
  unfold branch
  ipra_cases (zero_or_succ (digitAt d N a i)) as [z,s] with [rel,wa,wb,room,h,hi,hj]
  · ipra_rw [active_of_zero _ _ _ _ z]
    ipra_ring
  ipra_cases (zero_or_succ (digitAt d U b j)) as [z,t] with [s,rel,wa,wb,room,h,hi,hj]
  · ipra_rw [active_of_zero _ _ _ _ z]
    ipra_ring
  have left := lower_word _ _ _ _ _ wa room hi (Common.one_le_of_pos s)
  have right := lower_word _ _ _ _ _ wb room hj (Common.one_le_of_pos t)
  have eq := layer_at _ _ _ _ _ _ _ _ _ _ _ _ h (le_trans (le_succ_self _) room) left right
  exact congrMul (mul_comm _ _) (entry_congr (product_congr _ _ _ (adjoint_at _ _ _ _ _ _ rel hi hj) eq)
    (.eqRefl _))

theorem box_reverse (p F S H M L d N U a b l k : PTm n)
    (rel : Γ ⊢[PRAAx] adjoint M L N U)
    (wa : Γ ⊢[PRAAx] degreeWord d N a (succ k)) (wb : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (h : Γ ⊢[PRAAx] layer p F S H M L d N U k) :
    Γ ⊢[PRAAx] boxSum branches N U (datum p F S H M d N U a b l) ≐
      boxSum branches U N (datum p F S H L d U N b a l) := by
  refine (fubini _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj] with [rel,wa,wb,room,h] using [subst_adjoint,subst_degreeWord,subst_layer,subst_datum]
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [rel,wa,wb,room,h,hj] using [subst_adjoint,subst_degreeWord,subst_layer,subst_datum]
  refine ((VectorGrid.read_column _ _ _ _).eqTrans (branch_at _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (branch_reverse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rel wa wb room h hi hj).eqTrans
    ((VectorGrid.read_row _ _ _ _).eqTrans (branch_at _ _ _ _ _ _ _ _ _ _ _ _ _)).eqSymm

#print axioms branch_reverse
#print axioms box_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
