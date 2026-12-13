import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermMultiply
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermSelector

/-! Each block of a product with a linear form tests the predecessor exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord)
open LiftSubst

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selector_coordinate (P b t l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody selector vectors) t (pairT (pairT P b) l) ≐
      eqb (exponent P t) b * entry (vector P t) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (selector_at _ _ _)
    (entry_congr (vector_at _ _ _) (.eqRefl _)))

theorem selector_offset (p F S H P M d U i b k t j l : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous d U P k) (w : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d)
    (ht : Γ ⊢[PRAAx] lt t (count P)) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] inst2 (offB (coordinateBody selector vectors)) t
      (pairT (count P*j) (pairT (pairT (product p F S H P (linear M d U i)) b) l)) ≐
      active d U b j * inst2 (coordinateBody mixedSelector mixedBody) t
        (pairT (mulData p F S H (cell M i j) P (lower d b j)) l) := by
  have hj' := lt_congr (.eqRefl _) (linear_count M d U i).eqSymm hj
  have e := (product_exponent p F S H P _ t j ht hj').eqTrans
    (congrAdd (linear_exponent M d U i j hj) (.eqRefl _))
  have v := (product_vector p F S H P _ t j ht hj').eqTrans
    (product_congr _ _ _ (linear_vector M d U i j hj) (.eqRefl _))
  have s := (Common.congrEqb e (.eqRefl b)).eqTrans
    (selector_add d U _ b j k (word_at d U P k t h ht) w room hj)
  refine (inst2_offB_pair _ _ _ _).eqTrans ((selector_coordinate _ _ _ _).eqTrans ?_)
  refine (congrMul s (entry_congr v (.eqRefl _))).eqTrans ((mul_assoc _ _ _).eqTrans ?_)
  exact congrMul (.eqRefl _) (mixed_coordinate _ _ _ _ _ _ _ _ _).eqSymm

#print axioms selector_coordinate
#print axioms selector_offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
