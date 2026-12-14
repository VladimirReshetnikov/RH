import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyOccurrences
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingAtom

/-! Place every occurrence of a homogeneous exponent list at its graded address. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Evaluation of all occurrences at a declared degree, with coefficient V. -/
def degreeList (d U q F P V h : PTm n) :=
  evalOccurrences degreeAddress listVector q F (wordLength d U) (count P) (listData d U q F P V h)
ipra_subst degreeList [subst_evalOccurrences,subst_wordLength,subst_count,subst_listData]

theorem packed_frequency (d U q F P V h : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (pure : Γ ⊢[PRAAx] homogeneous d U P h) (hh : Γ ⊢[PRAAx] le h d) :
    Γ ⊢[PRAAx] wordTable d U q F (frequencyTable d U q F P V) ≐ degreeList d U q F P V h := by
  ipra_rw [plain_occurrences d U q F P V h hq] using [subst_wordTable]
  refine word_table_occurrences_same _ _ _ _ _ _ _ _ _ _ hh ?_
  ipra_enter [hi] with [pure] using [subst_count,subst_homogeneous,subst_listData]
  ipra_rw [plain_address_at] using [subst_word,subst_wordIndex]
  exact .andI (word_at _ _ _ _ _ pure hi) (degree_address_at _ _ _ _ _ _ _ _)

theorem packed_coupling_atom (p d Q b m T B e j q F V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (hq : Γ ⊢[PRAAx] le one q) (room : Γ ⊢[PRAAx] le (couplingDegree p e j) d) :
    let U := volume Q b m
    Γ ⊢[PRAAx] wordTable d U q F (couplingAtom p d Q b m T e j q F V) ≐
      degreeList d U q F (poweredGammaWords p d Q b m T e j) V (couplingDegree p e j) := by
  dsimp only
  ipra_rw [coupling_atom_hit _ _ _ _ _ _ _ _ _ _ _ room] using [subst_wordTable]
  exact packed_frequency _ _ _ _ _ _ _ hq (powered_gamma_homogeneous _ _ _ _ _ _ _ _ _ hp perm room) room

#print axioms packed_frequency
#print axioms packed_coupling_atom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
