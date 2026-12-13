import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveBlocks

/-! The collected coefficients are invariant under exchanging the last two factors. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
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
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at)
open LiftSubst (selector vectors selector_at vector_at coeff subst_coeff coeff_at partialSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_blocks (p F S H P Q R j l q : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (coeff q F (product p F S H P (product p F S H Q R)) j) l ≐
      rem (ap2 (sumF (blkB coefficientBody)) (count R * count Q) (blocks p F S H P Q R j l)) q := by
  have e : Γ ⊢[PRAAx] count (product p F S H P (product p F S H Q R)) ≐
      count R * count Q * count P := by
    ipra_rw [product_count p F S H P (product p F S H Q R),product_count p F S H Q R]
    ipra_ring
  refine (coeff_at _ _ _ _ _ hl).eqTrans ?_
  refine congrAp2 remF ?_ (.eqRefl _)
  exact (congrAp2 (sumF coefficientBody) e (.eqRefl _)).eqTrans (block_sum coefficientBody _ _ _)

theorem swap_coordinate (p F S H P Q R j l q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (coeff q F (product p F S H P (product p F S H Q R)) j) l ≐
      entry (coeff q F (product p F S H P (product p F S H R Q)) j) l := by
  refine (coefficient_blocks _ _ _ _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (coefficient_blocks _ _ _ _ _ _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF (transpose_sum _ _ _ _ _ _ (blocks_transpose _ _ _ _ _ _ _ _ _ hp hF)) (.eqRefl _)

theorem swap_coefficient (p F S H P Q R j q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeff q F (product p F S H (product p F S H P Q) R) j ≐
      coeff q F (product p F S H (product p F S H P R) Q) j := by
  ipra_rw [associate p F S H P Q R hp hF,associate p F S H P R Q hp hF] using [subst_coeff]
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hF] using [subst_prime,subst_product,subst_coeff]
  exact swap_coordinate _ _ _ _ _ _ _ _ _ _ hp hF hl

#print axioms coefficient_blocks
#print axioms swap_coordinate
#print axioms swap_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
