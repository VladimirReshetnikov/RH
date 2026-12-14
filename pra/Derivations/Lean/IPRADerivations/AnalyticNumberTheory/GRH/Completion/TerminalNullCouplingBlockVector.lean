import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPowerVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectors

/-! The vector of a sparse term is the product of its chosen coefficient vectors, in the same order as the coordinate expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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
open HeckeColengthResidueAlgebra (product_congr product_fold_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_vector_step (p F S H J V W t L i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] sameWidth V W L)
    (hi : Γ ⊢[PRAAx] lt i L)
    (ih : Γ ⊢[PRAAx] vector (blocks p F S H J V i) (lowTerm p J W t i) ≐
      bandProduct p F S H (flatVectors p J L V W t) (repeatedCount p J i)) :
    Γ ⊢[PRAAx] vector (blocks p F S H J V (succ i)) (lowTerm p J W t (succ i)) ≐
      bandProduct p F S H (flatVectors p J L V W t) (repeatedCount p J (succ i)) := by
  refine (prefix_append p F S H J V W t L i hW size hi).sndE.eqTrans ?_
  ipra_rw [ih,repeated_count_succ] using [subst_liftMul,subst_bandProduct]
  refine power_vector_fold p F S H (entry V i) W t (repeatedCount p J i)
    (flatVectors p J L V W t) (pw p (entry J i)) hp hF hW (same_width_at _ _ _ _ size hi) ?_
  ipra_enter [hv] with [hi] using [subst_flatVectors,subst_entry,subst_repeatedCount]
  exact flat_vectors_at _ _ _ _ _ _ _ _ hi hv

theorem blocks_vector (p F S H J V W t L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] sameWidth V W L)
    (ht : Γ ⊢[PRAAx] lt t (pw W (repeatedCount p J L))) :
    Γ ⊢[PRAAx] vector (blocks p F S H J V L) t ≐
      bandProduct p F S H (flatVectors p J L V W t) (repeatedCount p J L) := by
  suffices aux : ∀ (m : PTm n), (Γ ⊢[PRAAx] le m L) →
      (Γ ⊢[PRAAx] vector (blocks p F S H J V m) (lowTerm p J W t m) ≐
        bandProduct p F S H (flatVectors p J L V W t) (repeatedCount p J m)) by
    have h := aux L (le_refl _)
    ipra_rw [low_term_end _ _ _ _ _ ht] at h using [subst_vector]
    exact h
  intro m hm
  ipra_induct_upto m using [subst_vector,subst_blocks,subst_lowTerm,subst_bandProduct,
    subst_flatVectors,subst_repeatedCount]
  · unfold blocks repeatedCount
    ipra_rw [block_expansion_zero,low_term_zero,sum_zero] using [subst_vector,subst_bandProduct]
    exact (initial_term p F S H).sndE.eqTrans (product_fold_zero bandEntry _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hp,hF,hW,size,hm] using [subst_prime,subst_sameWidth,
      subst_vector,subst_blocks,subst_lowTerm,subst_bandProduct,subst_flatVectors,subst_repeatedCount]
    ipra_scope i sh Δ shifting [p,F,S,H,J,V,W,t,L]
    exact block_vector_step p' F' S' H' J' V' W' t' L' i hp hF hW size (le_trans hi hm) ih

#print axioms block_vector_step
#print axioms blocks_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
