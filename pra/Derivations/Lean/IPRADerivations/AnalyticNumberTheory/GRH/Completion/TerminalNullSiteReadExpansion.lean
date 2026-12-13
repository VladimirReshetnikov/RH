import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSupport

/-! Test multiplication against each basis vector in the live range of the right factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_step (p F S H A X e z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (lo : Γ ⊢[PRAAx] low F X e)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ le (var 0) (Syn.shift e) ⟶
      rem (value (Syn.shift F) (liftMul (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
        (Syn.shift A) (coordinateVector (Syn.shift F) (var 0))) (Syn.shift z))
        (pw (Syn.shift p) (succ (Syn.shift H))) ≐
      rem (value (Syn.shift F) (Syn.shift A) (Syn.shift z) * pw (Syn.shift z) (var 0))
        (pw (Syn.shift p) (succ (Syn.shift H))))) :
    Γ ⊢[PRAAx] rem (value F (liftMul p F S H A X) z) (pw p (succ H)) ≐
      rem (value F A z * value F X z) (pw p (succ H)) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  ipra_rw [step_expansion p F S H A X hp hF] using [subst_value]
  refine (value_weighted _ _ _ _ _ _ _ hq).eqTrans
    (rem_sum_factor _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq,lo] using [subst_stepData,subst_low,subst_value]
  ipra_scope i sh Δ shifting [p,F,S,H,A,X,e,z]
  have a := (term_at stepWeight stepVector F' z' (stepData p' F' S' H' A' X') i (Γ := Δ))
  ipra_rw [step_weight_at,step_vector_at] at a using [subst_value]
  refine (congrAp2 remF a (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (congrMul (.eqRefl _) (value_at _ _ _).eqSymm) (.eqRefl _))
  have rule := h.allOpen.wk.impE hi
  ipra_cases lt_or_le e' i as [late,early] with [hq,lo,hi,rule]
  · ipra_rw [off _ _ _ _ lo hi late,zero_mul,zero_mul,mul_zero]
  · refine (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _) (rule.impE early)).eqTrans ?_
    exact congrAp2 remF ((mul_assoc _ _ _).eqSymm.eqTrans
      ((congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _))) (.eqRefl _)

#print axioms value_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
