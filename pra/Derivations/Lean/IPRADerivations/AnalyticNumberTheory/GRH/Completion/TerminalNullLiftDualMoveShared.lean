import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveSuffix

/-! Columns strictly after the changed index produce a common suffix in both expansions. -/

set_option autoImplicit false
set_option maxHeartbeats 675000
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

theorem common_column (p F S H M d U A B N i j : PTm n)
    (same : Γ ⊢[PRAAx] unchanged A B N i) (lo : Γ ⊢[PRAAx] lt i j)
    (hi : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] columnPower p F S H M d U A j ≐ columnPower p F S H M d U B j := by
  unfold columnPower
  ipra_rw [unchanged_at A B N i j same hi (Order.ne_symm (Common.ne_of_lt lo))] using [subst_power]

theorem suffix_bound (s j k N : PTm n) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] le (s + succ k) N) :
    Γ ⊢[PRAAx] lt (s+j) N :=
  le_trans (le_congr (add_succ s j) (.eqRefl _) (add_le_add_left s (Order.succ_le_succ hj))) hk

theorem common_suffix (p F S H M d U A B N i k : PTm n)
    (same : Γ ⊢[PRAAx] unchanged A B N i) (hk : Γ ⊢[PRAAx] le (succ i + succ k) N) :
    Γ ⊢[PRAAx] suffix p F S H M d U A (succ i) k ≐ suffix p F S H M d U B (succ i) k := by
  ipra_induct_upto k using [subst_suffix]
  · have hi := lt_congr (add_zero _) (.eqRefl _) (suffix_bound _ _ _ _ (zero_le k) hk)
    refine (suffix_zero _ _ _ _ _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (suffix_zero _ _ _ _ _ _ _ _ _).eqSymm)
    exact common_column _ _ _ _ _ _ _ _ _ _ _ _ same (le_refl _) hi
  · ipra_step [ih,hj] with [same,hk] using [subst_suffix,subst_unchanged]
    ipra_scope j sh Δ shifting [p,F,S,H,M,d,U,A,B,N,i,k]
    have hi := suffix_bound (succ i') (succ j) k' N' hj hk
    have e := common_column p' F' S' H' M' d' U' A' B' N' i' _ same (le_add_right _ _) hi
    ipra_rw [suffix_succ p' F' S' H' M' d' U' A' _ j,suffix_succ p' F' S' H' M' d' U' B' _ j,
      ih,e] using [subst_product]

#print axioms common_column
#print axioms suffix_bound
#print axioms common_suffix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
