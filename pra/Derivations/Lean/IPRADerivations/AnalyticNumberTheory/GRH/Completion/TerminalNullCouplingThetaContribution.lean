import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPlan
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceWordsCongr

/-! A coordinate formula for the contribution of a single term before summing. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Contribution to coordinate l of source word j for an ordered list
of length L and a prefactor word z. The frequency counts all occurrences
in the product of coupling powers with this prefactor. -/
def contribution (a : FamilyNetwork n) (b D d F R S X V W Λ j l L A B z : PTm n) :=
  let q := pw a.p (d+d)
  let c := factor q d F R S V W Λ A B L z
  let Z := localNumerator q F R S a.p D d L X c
  expWeight a.p d L * entry Z l * wordFrequency (sourceWords a b d A B L z) j

theorem contribution_congr (a : FamilyNetwork n) (b D d F R S X V W Λ j l L A B A' B' z : PTm n)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift A') (var 0)))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift B) (var 0) ≐ entry (Syn.shift B') (var 0))) :
    Γ ⊢[PRAAx] contribution a b D d F R S X V W Λ j l L A B z ≐
      contribution a b D d F R S X V W Λ j l L A' B' z := by
  have w := source_words_congr a b d A B A' B' L z ha hb
  have f := factor_congr (pw a.p (d+d)) d F R S V W Λ A B A' B' L z ha hb
  dsimp only [contribution]
  ipra_rw [w,f] using [subst_localNumerator,subst_entry,subst_wordFrequency]

def term (a : FamilyNetwork n) (b D d F R S X V W Λ j l i : PTm n) :=
  let U := volume a.Q b a.m
  contribution a b D d F R S X V W Λ j l (blocks a.r d U i) (edgeList a.r d U i)
    (powerList a.r d U i) (letter d U i)

#print axioms contribution_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
