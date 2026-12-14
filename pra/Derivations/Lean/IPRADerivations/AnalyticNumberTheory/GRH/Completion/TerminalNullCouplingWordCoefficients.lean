import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMultiplicityReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordList

/-! Count the occurrences in each source list to obtain its coefficient table. Reading the table agrees with summing the monomials. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordCoefficients (J : PTm 1) (P : PTm 2) : PTm 3 :=
  multiplicity (inst2 P (var 1) (var 2)) (inst1 J (var 2)) (var 0)

theorem word_coefficients_at (J : PTm 1) (P : PTm 2) (j t x : PTm n) :
    inst3 (wordCoefficients J P) j t x = multiplicity (inst2 P t x) (inst1 J x) j := by
  ipra_eval [wordCoefficients,subst_multiplicity,subst_inst2,subst_inst1]

theorem read_word_list (p F S H d U J : PTm 1) (P : PTm 2) (x t X : PTm n)
    (hJ : Γ ⊢[PRAAx] le (pw (succ (inst1 d x)) (inst1 U x)) (inst1 J x))
    (hpure : Γ ⊢[PRAAx] homogeneous (inst1 d x) (inst1 U x) (inst2 P t x) (inst1 d x)) :
    Γ ⊢[PRAAx] readSource p F S H d U (wordCoefficients J P) (inst1 J x) x t X ≐
      wordValue (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) X
        (inst1 d x) (inst1 U x) (inst2 P t x) := by
  refine read_multiplicity _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hpure (word_count _ _ _ _ _ _ _ _) ?_ ?_
  · ipra_enter [hi] using [subst_wordList,subst_inst1,subst_inst2]
    exact word_vector _ _ _ _ _ _ _ _ _ hi
  · ipra_enter [_hj] using [subst_inst1,subst_inst2]
    rw [word_coefficients_at]
    exact .eqRefl _

#print axioms word_coefficients_at
#print axioms read_word_list

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
