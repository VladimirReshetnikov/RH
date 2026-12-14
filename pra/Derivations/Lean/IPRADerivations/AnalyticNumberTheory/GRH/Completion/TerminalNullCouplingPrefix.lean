import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldCount

/-! Count the terms retained by each prefix and select its low digits from a single full term index. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameWidth (V W L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ count (entry (Syn.shift V) (var 0)) ≐ Syn.shift W)
ipra_subst sameWidth [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_count]

def blocks (p F S H J V i : PTm n) :=
  blockExpansion p F S H (initial p F S H) J V i
ipra_subst blocks [subst_blockExpansion,subst_initial]

def lowTerm (p J W t i : PTm n) := rem t (pw W (repeatedCount p J i))
ipra_subst lowTerm [rem,subst_ap2,subst_repeatedCount]

def nextTerm (p J W t i : PTm n) :=
  rem (quo t (pw W (repeatedCount p J i))) (pw W (pw p (entry J i)))
ipra_subst nextTerm [rem,quo,subst_ap2,subst_entry,subst_repeatedCount]

theorem same_width_at (V W L i : PTm n) (h : Γ ⊢[PRAAx] sameWidth V W L)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx] count (entry V i) ≐ W := by
  ipra_elim h at i with [hi] using [sameWidth,subst_entry,subst_count]

theorem prefix_count (p F S H J V W L i : PTm n) (h : Γ ⊢[PRAAx] sameWidth V W L)
    (hi : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] count (blocks p F S H J V i) ≐ pw W (repeatedCount p J i) := by
  refine (block_count p F S H (initial p F S H) J V i W ?_).eqTrans ?_
  · ipra_enter [hj] with [hi] using [subst_entry,subst_count]
    exact h.allOpen.wk.impE (lt_of_lt_of_le hj hi)
  exact (congrMul (count_make (var 1) one _) (.eqRefl _)).eqTrans (one_mul _)

theorem low_term_zero (p J W t : PTm n) :
    Γ ⊢[PRAAx] lowTerm p J W t zero ≐ zero := by
  unfold lowTerm repeatedCount
  ipra_rw [sum_zero,pw_zero] using [rem,pw]
  exact (div_mod_unique_at (d := one) (.eqRefl one)
    (show Γ ⊢[PRAAx] t ≐ one*t+zero by ipra_ring) (le_refl one)).andE₂

theorem low_term_end (p J W t L : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (pw W (repeatedCount p J L))) :
    Γ ⊢[PRAAx] lowTerm p J W t L ≐ t :=
  (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)) ht).andE₂

#print axioms same_width_at
#print axioms prefix_count
#print axioms low_term_zero
#print axioms low_term_end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
