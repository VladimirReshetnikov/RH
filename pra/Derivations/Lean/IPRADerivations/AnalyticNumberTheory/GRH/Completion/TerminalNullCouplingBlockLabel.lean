import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPowerLabel

/-! Sum the exponents of the individual powered factors to recover the exponent of the selected term of the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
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

def powerLabel (p F S H J V W t i : PTm n) :=
  exponent (power p F S H (entry V i) (pw p (entry J i))) (nextTerm p J W t i)
ipra_subst powerLabel [subst_exponent,subst_power,subst_entry,subst_nextTerm]

def blockLabels (p F S H J V W t L Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    powerLabel (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift J)
      (Syn.shift V) (Syn.shift W) (Syn.shift t) (var 0) ≐ entry (Syn.shift Y) (var 0))
ipra_subst blockLabels [Syn.subst_shift,Syn.shift_subst,subst_powerLabel,subst_entry]

theorem blocks_label (p F S H J V W t L Y : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] sameWidth V W L)
    (labels : Γ ⊢[PRAAx] blockLabels p F S H J V W t L Y)
    (ht : Γ ⊢[PRAAx] lt t (pw W (repeatedCount p J L))) :
    Γ ⊢[PRAAx] exponent (blocks p F S H J V L) t ≐ totalDegree Y L := by
  suffices aux : Γ ⊢[PRAAx] exponent (blocks p F S H J V L) (lowTerm p J W t L) ≐ totalDegree Y L by
    ipra_rw [low_term_end _ _ _ _ _ ht] at aux using [subst_exponent]
    exact aux
  ipra_induct_upto L using [subst_exponent,subst_blocks,subst_lowTerm,totalDegree]
  · unfold blocks
    ipra_rw [degree_zero,block_expansion_zero,low_term_zero] using [subst_exponent]
    exact (initial_term p F S H).fstE
  · ipra_step [ih,hi] with [hW,size] using [subst_sameWidth,subst_exponent,
      subst_blocks,subst_lowTerm,totalDegree]
    ipra_scope i sh Δ shifting [p,F,S,H,J,V,W,t,L]
    have label := labels.allOpen.wk.wk.impE hi
    refine (prefix_append p' F' S' H' J' V' W' t' L' i hW size hi).fstE.eqTrans ?_
    exact (add_comm _ _).eqTrans ((congrAdd ih label).eqTrans (degree_succ _ _).eqSymm)

#print axioms blocks_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
