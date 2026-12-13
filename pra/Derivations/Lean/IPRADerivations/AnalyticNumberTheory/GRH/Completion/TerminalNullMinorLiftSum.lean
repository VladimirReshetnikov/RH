import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftTerm

/-! Commute the two finite sums to give every padded input word
the same list of evaluation weights, indexed by grid tuples. -/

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
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalFubini (columnFirst rowSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agrees_sum (p F S H Q A l J c D B v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B) :
    let U := bound D B F Q
    let d := fixedData p F S H Q A l J c U
    let T := table p F H J c D B v Q
    Γ ⊢[PRAAx] qAgrees p (succ H) (visibleNat (projectedSum p F S H Q A T l))
      (columnFirst square (pw F Q) (pw (succ U) Q) (fullData d D B v (succ U) Q)) := by
  intro U d T
  refine q_agree_congr (visible_sum projectedTerm _ _).eqSymm
    (GaussianRationalFubini.fubini square (pw F Q) (pw (succ U) Q) (fullData d D B v (succ U) Q)) ?_
  refine q_agree_sum (embedBody (natCode projectedTerm)) (rowSumBody square) p (succ H) (pw F Q)
    (pairT (projectData p F S H Q A T) l) (pairT (pw (succ U) Q) (fullData d D B v (succ U) Q))
    hp ?_
  unfold T d U
  ipra_enter [_hw] with [hp,hF,hB] using [subst_pairT,subst_projectData,subst_prime,subst_table,
    subst_fixedData,subst_fullData,subst_bound]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact agrees_term _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hB

#print axioms agrees_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
