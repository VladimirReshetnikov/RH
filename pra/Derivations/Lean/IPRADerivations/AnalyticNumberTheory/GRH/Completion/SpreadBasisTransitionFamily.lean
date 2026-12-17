import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTransitionTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaugeTranslations

/-! # Local generator and translation laws from arrays of class transitions

Each matrix in V has its own table of small transition data in K.
The class tests are shared by all of them at a given prime. The source
and the target can have different cells and numbers of classes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalCyclicAction (integralGauges subst_integralGauges matchesEntries gaugeBody
  translates_of_gauges_eq)
open RationalFullRankSolver (fullColumns subst_fullColumns full_block_bases subst_leftInverse)
open RationalLocalClearing (integralTranslates)
open RationalMatrixAlgebra (subst_integralRect subst_matMul)
open TerminalSourceFamilyTable (familyAt tableSize subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transitionFamily (p S q c C T m N r V K f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    transitionTable (Syn.shift p) (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift C)
      (Syn.shift T) (Syn.shift m) (Syn.shift N) (Syn.shift r)
      (entry (Syn.shift V) (var 0)) (entry (Syn.shift K) (var 0)))

ipra_subst transitionFamily [Syn.subst_shift,Syn.shift_subst,subst_transitionTable,subst_entry]

variable {p S q c C T m N r V K f i s : PTm n}

theorem family_transition_at (h : Γ ⊢[PRAAx] transitionFamily p S q c C T m N r V K f)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] transitionTable p S q c C T m N r (entry V i) (entry K i) := by
  ipra_elim h at i with [hi] using [transitionFamily,subst_transitionTable,subst_entry]

variable (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c r)
    (ranks : Γ ⊢[PRAAx] testRanks S q c C T m N r)

include hp hc ht dim ranks

theorem full_sum_test :
    Γ ⊢[PRAAx] fullColumns (sumTest p S q c C T m N r) s s := by
  ipra_rw [dim] using [subst_fullColumns]
  exact full_block_bases (regular_tests hp hc ht ranks)

theorem transition_gauges (h : Γ ⊢[PRAAx] transitionFamily p S q c C T m N r V K f) :
    Γ ⊢[PRAAx] integralGauges p (sumTest p S q c C T m N r) V s f := by
  ipra_rw [dim] using [subst_integralGauges]
  unfold integralGauges
  ipra_enter [hi] with [hp,hc,ht,ranks,h] using [subst_prime,subst_tableSize,subst_familyAt,
    subst_length,subst_testRanks,subst_transitionFamily,subst_entry,subst_sumTest,subst_sumWidth,
    subst_integralRect,subst_matMul,subst_leftInverse]
  exact transition_integral hp hc ht ranks (family_transition_at h hi)

theorem transition_translates {U : PTm 2} {y : PTm n}
    (h : Γ ⊢[PRAAx] transitionFamily p S q c C T m N r V K f)
    (e : Γ ⊢[PRAAx] matchesEntries U V s f y) :
    let F := sumTest p S q c C T m N r
    Γ ⊢[PRAAx] integralTranslates U gaugeBody p F s s f y (pairT F (pairT s V)) :=
  translates_of_gauges_eq (full_sum_test hp hc ht dim ranks)
    (transition_gauges hp hc ht dim ranks h) e

#print axioms full_sum_test
#print axioms transition_gauges
#print axioms transition_translates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
