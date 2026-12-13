import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftSpacing

/-! Read one coordinate of a retained word. Its integer residue agrees
with the gated coefficient on the signed real axis. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate (p F H J c D B v Q s l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] lt s Q) (hl : Γ ⊢[PRAAx] lt l F) :
    let i := digit B v s
    Γ ⊢[PRAAx] qAgrees p (succ H)
      (visibleNat (entry (entry (table p F H J c D B v Q) s) l))
      (spaced (siteWeight p J c s) l (MinorSite.polynomial D s i) (MinorSite.degree D s i)) := by
  refine q_agree_congr (visible_congr (entry_congr
    (table_at p F H J c D B v Q s hs).eqSymm (.eqRefl l))) (.eqRefl _) ?_
  exact cell_residue p (succ H) F (siteWeight p J c s) l
    (retainedFilling (tupleFamily D s) (digit B v s)) (MinorSite.radix D s) (MinorSite.count D s) hp hl

theorem visible_word_at (F T w s : PTm n) :
    Γ ⊢[PRAAx] inst2 (visibleNat wordWeightBody) s (pairT F (pairT T w)) ≐
      visibleNat (entry (entry T s) (digit F w s)) := by
  simp only [inst2,subst_visibleNat]
  exact visible_congr (word_weight_at _ _ _ _)

#print axioms coordinate
#print axioms visible_word_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
