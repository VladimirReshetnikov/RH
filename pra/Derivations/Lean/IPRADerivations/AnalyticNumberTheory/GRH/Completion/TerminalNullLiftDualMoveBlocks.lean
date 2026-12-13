import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveSwap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveTranspose

/-! Exchange the two outer dimensions of the coefficient sum, leaving the prefix block intact. -/

set_option autoImplicit false
set_option maxHeartbeats 725000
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

def coefficientBody : PTm 2 := coordinateBody selector vectors

theorem coefficient_at (P j l i : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody i (pairT (pairT P j) l) ≐
      eqb (exponent P i) j * entry (vector P i) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans
    (congrMul (LiftSubst.selector_at _ _ _) (entry_congr (LiftSubst.vector_at _ _ _) (.eqRefl _)))

theorem coefficient_congr (P Q j l u v : PTm n) (e : Γ ⊢[PRAAx] term P u ≐ term Q v) :
    Γ ⊢[PRAAx] inst2 coefficientBody u (pairT (pairT P j) l) ≐
      inst2 coefficientBody v (pairT (pairT Q j) l) := by
  refine (coefficient_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (coefficient_at _ _ _ _).eqSymm)
  exact congrMul (Common.congrEqb (congrFst e) (.eqRefl _)) (entry_congr (congrSnd e) (.eqRefl _))

def blocks (p F S H P Q R j l : PTm n) :=
  pairT (count P) (pairT (pairT (product p F S H P (product p F S H Q R)) j) l)
ipra_subst blocks [subst_count,subst_product]

theorem swap_block (p F S H P Q R j l a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] lt a (count Q)) (hb : Γ ⊢[PRAAx] lt b (count R)) :
    Γ ⊢[PRAAx] inst2 (blkB coefficientBody) (b*count Q+a) (blocks p F S H P Q R j l) ≐
      inst2 (blkB coefficientBody) (a*count R+b) (blocks p F S H P R Q j l) := by
  unfold blocks
  refine (blk_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (blk_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hF,ha,hb] using [subst_prime,subst_product,subst_count]
  refine (inst2_offB_pair _ _ _ _).eqTrans (Prf.eqTrans ?_ (inst2_offB_pair _ _ _ _).eqSymm)
  exact coefficient_congr _ _ _ _ _ _ (swap_term _ _ _ _ _ _ _ _ _ _ hp hF hi ha hb)

theorem blocks_transpose (p F S H P Q R j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] transposes (blkB coefficientBody) (blkB coefficientBody) (count R) (count Q)
      (blocks p F S H P Q R j l) (blocks p F S H P R Q j l) := by
  unfold transposes
  ipra_enter [ha] with [hp,hF] using [subst_prime,subst_rowMatches,subst_count,subst_blocks]
  unfold rowMatches
  ipra_enter [hb] with [hp,hF,ha] using [subst_prime,subst_count,subst_blocks]
  exact swap_block _ _ _ _ _ _ _ _ _ _ _ hp hF ha hb

#print axioms coefficient_at
#print axioms coefficient_congr
#print axioms swap_block
#print axioms blocks_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
