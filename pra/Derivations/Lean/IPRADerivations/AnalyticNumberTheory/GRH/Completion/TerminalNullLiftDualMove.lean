import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveShared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveExchange

/-! A change of one in a single exponent extracts one linear factor coefficient by coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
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
open LiftSubst (coeff subst_coeff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem move_with_suffix (p F S H M d U A B N i j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] lt i N)
    (bump : Γ ⊢[PRAAx] entry A i ≐ succ (entry B i)) (same : Γ ⊢[PRAAx] unchanged A B N i)
    (hk : Γ ⊢[PRAAx] le (succ i + succ k) N) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] coeff q F (expansion p F S H M d U A (succ i + succ k)) j ≐
      coeff q F (product p F S H (expansion p F S H M d U B (succ i + succ k)) (linear M d U i)) j := by
  intro q
  have pre := move_prefix p F S H M d U A B N i hp hF hi bump same
  have rest := common_suffix p F S H M d U A B N i k same hk
  ipra_rw [split_expansion p F S H M d U A (succ i) k hp hF,
    split_expansion p F S H M d U B (succ i) k hp hF,pre,rest] using [subst_product,subst_coeff]
  exact swap_coefficient p F S H _ _ _ j q hp hF

/-- Remove one occurrence of the ith linear form and append it as the last factor.
The remaining exponents may be arbitrary, and j ranges over all natural addresses. -/
theorem move (p F S H M d U A B N i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] lt i N)
    (bump : Γ ⊢[PRAAx] entry A i ≐ succ (entry B i)) (same : Γ ⊢[PRAAx] unchanged A B N i) :
    Γ ⊢[PRAAx] coeff (pw p (succ H)) F (expansion p F S H M d U A N) j ≐
      coeff (pw p (succ H)) F (product p F S H (expansion p F S H M d U B N) (linear M d U i)) j := by
  ipra_cases (zero_or_succ (monus N (succ i))) as [last,more] with [hp,hF,hi,bump,same]
  · have len := (eq_add_of_le hi).eqTrans ((congrAdd (.eqRefl _) last).eqTrans (add_zero _))
    ipra_rw [len,move_prefix p F S H M d U A B N i hp hF hi bump same] using
      [subst_coeff,subst_expansion,subst_product]
  · have len := (eq_add_of_le hi).eqTrans (congrAdd (.eqRefl _) more)
    have hk := le_congr len (.eqRefl _) (le_refl N)
    ipra_rw [len] using [subst_coeff,subst_expansion,subst_product]
    exact move_with_suffix p F S H M d U A B N i j _ hp hF hi bump same hk

#print axioms move_with_suffix
#print axioms move

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
