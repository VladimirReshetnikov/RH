import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationRing

/-! Rebracketing the sparse product preserves the mixed-radix position of each term. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (count subst_count product subst_product product_count product_term product_exponent
  product_vector term subst_term vector subst_vector exponent subst_exponent)


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem index_bound (P Q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] lt (count P*j+i) (count P * count Q) :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl i)) (mul_comm _ _) (Order.mul_add_lt_mul hj hi)

theorem live_index (p F S H P Q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] lt (count P*j+i) (count (product p F S H P Q)) :=
  lt_congr (.eqRefl _) (product_count p F S H P Q).eqSymm (index_bound _ _ _ _ hi hj)

theorem term_congr (P : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] term P i ≐ term P j := entry_congr (.eqRefl _) e

theorem associate_at (p F S H P Q R i j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (count P)) (hj : Γ ⊢[PRAAx] lt j (count Q))
    (hk : Γ ⊢[PRAAx] lt k (count R)) :
    let t := count P*(count Q*k+j)+i
    Γ ⊢[PRAAx] term (product p F S H (product p F S H P Q) R) t ≐
      term (product p F S H P (product p F S H Q R)) t := by
  intro t
  have a : Γ ⊢[PRAAx] t ≐ count (product p F S H P Q)*k + (count P*j+i) := by
    dsimp only [t]
    ipra_rw [product_count]
    ipra_ring
  refine (term_congr _ a).eqTrans ?_
  refine (product_term p F S H _ R _ k (live_index p F S H P Q i j hi hj) hk).eqTrans ?_
  refine Prf.eqTrans ?_ (product_term p F S H P _ i _ hi (live_index p F S H Q R j k hj hk)).eqSymm
  refine congrPairT ?_ ?_
  · ipra_rw [product_exponent p F S H P Q i j hi hj,product_exponent p F S H Q R j k hj hk]
    exact (add_assoc _ _ _).eqSymm
  · refine (product_congr _ _ _ (.eqRefl _) (product_vector p F S H P Q i j hi hj)).eqTrans ?_
    exact (SlotEvaluation.assoc p F S H _ _ _ hp hF).eqSymm.eqTrans
      (product_congr _ _ _ (product_vector p F S H Q R j k hj hk).eqSymm (.eqRefl _))

#print axioms index_bound
#print axioms live_index
#print axioms term_congr
#print axioms associate_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
