import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveAssociate

/-! Swap the last two factors without changing the term at the transposed address. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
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

theorem block_live (p F S H P Q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] lt (j*count P+i) (count (product p F S H P Q)) :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (.eqRefl _) (live_index p F S H P Q i j hi hj)

theorem block_term (p F S H P Q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] term (product p F S H P Q) (j*count P+i) ≐ LiftSubst.pairTerm p F S H P Q i j :=
  (term_congr _ (congrAdd (mul_comm _ _) (.eqRefl i))).eqTrans (product_term p F S H P Q i j hi hj)

theorem swap_pair (p F S H Q R j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hj : Γ ⊢[PRAAx] lt j (count Q)) (hk : Γ ⊢[PRAAx] lt k (count R)) :
    Γ ⊢[PRAAx] term (product p F S H Q R) (k*count Q+j) ≐
      term (product p F S H R Q) (j*count R+k) :=
  (block_term p F S H Q R j k hj hk).eqTrans
    ((congrPairT (add_comm _ _) (lift_comm p F S H _ _ hp hF)).eqTrans
      (block_term p F S H R Q k j hk hj).eqSymm)

theorem swap_term (p F S H P Q R i j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (count P)) (hj : Γ ⊢[PRAAx] lt j (count Q))
    (hk : Γ ⊢[PRAAx] lt k (count R)) :
    Γ ⊢[PRAAx] term (product p F S H P (product p F S H Q R)) ((k*count Q+j)*count P+i) ≐
      term (product p F S H P (product p F S H R Q)) ((j*count R+k)*count P+i) := by
  have e := swap_pair p F S H Q R j k hp hF hj hk
  refine (block_term p F S H P _ i _ hi (block_live p F S H Q R j k hj hk)).eqTrans ?_
  refine Prf.eqTrans ?_ (block_term p F S H P _ i _ hi (block_live p F S H R Q k j hk hj)).eqSymm
  exact congrPairT (congrAdd (congrFst e) (.eqRefl _)) (product_congr _ _ _ (congrSnd e) (.eqRefl _))

#print axioms block_live
#print axioms block_term
#print axioms swap_pair
#print axioms swap_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
