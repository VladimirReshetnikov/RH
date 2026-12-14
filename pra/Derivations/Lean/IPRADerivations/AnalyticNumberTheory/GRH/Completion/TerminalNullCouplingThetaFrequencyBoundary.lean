import IPRADerivations.Algebra.FiniteSeries.WordOverflow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyProduct

/-! The empty product has one constant occurrence. A degree above the cutoff has none in storage. -/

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

theorem degree_list_overflow (d U q F P V h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] lt d h) :
    Γ ⊢[PRAAx] degreeList d U q F P V h ≐ jetZero q F (wordLength d U) := by
  refine eval_occurrences_overflow _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hd] using [subst_wordLength,subst_listData]
  ipra_rw [degree_address_at]
  exact word_index_overflow _ _ _ _ hd

theorem degree_list_unit (p d U q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] degreeList d U q F (initial p zero zero zero) (unit (monicPacket q F R S)) zero ≐
      jetUnit q F R S (wordLength d U) := by
  have len : Γ ⊢[PRAAx] count (initial p zero zero zero) ≐ one := count_make _ _ _
  have e : Γ ⊢[PRAAx] exponent (initial p zero zero zero) zero ≐ zero :=
    (initial_term _ _ _ _).fstE
  unfold degreeList
  ipra_rw [len] using [subst_evalOccurrences]
  refine eval_occurrences_unit _ _ _ _ _ _ _ _ hq hF hR ?_ (list_vector_at _ _ _ _ _ _ _ _)
  refine (degree_address_at _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [e] using [subst_wordIndex]
  exact word_index_zero _ _

/-- Even an omitted power may be expanded using the full occurrence list.
Every address of that list then lies beyond the truncation. -/
theorem degree_list_atom (p d Q b m T B e j q F V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (hq : Γ ⊢[PRAAx] le one q) :
    let U := volume Q b m
    Γ ⊢[PRAAx] wordTable d U q F (couplingAtom p d Q b m T e j q F V) ≐
      degreeList d U q F (poweredGammaWords p d Q b m T e j) V (couplingDegree p e j) := by
  dsimp only
  ipra_cases (lt_or_le d (couplingDegree p e j)) as [large,room] with [hp,perm,hq]
  · ipra_rw [coupling_atom_miss _ _ _ _ _ _ _ _ _ _ _ large] using [subst_wordTable]
    exact (word_table_zero _ _ _ _).eqTrans (degree_list_overflow _ _ _ _ _ _ _ hq large).eqSymm
  · exact packed_coupling_atom _ _ _ _ _ _ _ _ _ _ _ _ hp perm hq room

#print axioms degree_list_overflow
#print axioms degree_list_unit
#print axioms degree_list_atom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
