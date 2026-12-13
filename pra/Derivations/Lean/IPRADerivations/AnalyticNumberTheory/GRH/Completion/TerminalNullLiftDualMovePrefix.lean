import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveAssociate

/-! Separate the final linear factor at the unique changed exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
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
open LiftSubst (expansion subst_expansion expansion_succ linear subst_linear power subst_power power_succ
  params subst_params)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unchanged (A B N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg ((var 0) ≐ Syn.shift i) ⟶
    entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
ipra_subst unchanged [subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem unchanged_at (A B N i j : PTm n) (same : Γ ⊢[PRAAx] unchanged A B N i)
    (hj : Γ ⊢[PRAAx] lt j N) (hne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] entry A j ≐ entry B j := by
  ipra_elim same at j with [hj,hne] using [unchanged,subst_entry]

theorem before (p F S H M d U A B N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (same : Γ ⊢[PRAAx] unchanged A B N i) :
    Γ ⊢[PRAAx] expansion p F S H M d U A i ≐ expansion p F S H M d U B i := by
  ipra_induct_upto i using [subst_expansion]
  · exact (LiftSubst.expansion_zero p F S H M d U A).eqTrans
      (LiftSubst.expansion_zero p F S H M d U B).eqSymm
  · ipra_step [ih,hj] with [hi,same] using [subst_expansion,subst_unchanged]
    ipra_scope j sh Δ shifting [p,F,S,H,M,d,U,A,B,N,i]
    have e := unchanged_at A' B' N' i' j same (lt_of_lt_of_le hj (le_of_lt hi)) (Common.ne_of_lt hj)
    ipra_rw [expansion_succ p' F' S' H' M' d' U' A' j,expansion_succ p' F' S' H' M' d' U' B' j,
      ih,e] using [subst_product,subst_power]

theorem move_prefix (p F S H M d U A B N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] lt i N)
    (bump : Γ ⊢[PRAAx] entry A i ≐ succ (entry B i)) (same : Γ ⊢[PRAAx] unchanged A B N i) :
    Γ ⊢[PRAAx] expansion p F S H M d U A (succ i) ≐
      product p F S H (expansion p F S H M d U B (succ i)) (linear M d U i) := by
  have e := before p F S H M d U A B N i hi same
  ipra_rw [expansion_succ p F S H M d U A i,expansion_succ p F S H M d U B i,e,bump,
    power_succ] using [subst_power,subst_product]
  exact (associate p F S H _ _ _ hp hF).eqSymm

#print axioms unchanged_at
#print axioms before
#print axioms move_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
