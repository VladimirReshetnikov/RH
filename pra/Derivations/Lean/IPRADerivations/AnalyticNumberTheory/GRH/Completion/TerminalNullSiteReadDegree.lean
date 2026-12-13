import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationFilling

/-! Express a degree bound as a quantifier-free zero test on the high coordinates. -/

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

def tailBody : PTm 2 :=
  sg (monus (var 0) (fstT (var 1))) * entry (sndT (var 1)) (var 0)

def low (F A d : PTm n) :=
  ap2 (sumF tailBody) F (pairT d A) ≐ zero
ipra_subst low

theorem tail_at (A d l : PTm n) :
    Γ ⊢[PRAAx] inst2 tailBody l (pairT d A) ≐ sg (monus l d) * entry A l := by
  ipra_eval [tailBody,sg,subst_ap1,subst_entry]

theorem off (F A d l : PTm n) (lo : Γ ⊢[PRAAx] low F A d)
    (hl : Γ ⊢[PRAAx] lt l F) (hd : Γ ⊢[PRAAx] lt d l) : Γ ⊢[PRAAx] entry A l ≐ zero := by
  have eq := (tail_at A d l).eqSymm.eqTrans (sum_zero_elim tailBody lo hl)
  ipra_rw [sg_lt hd,one_mul] at eq
  exact eq

theorem degree (F A d : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶ lt (Syn.shift d) (var 0) ⟶
      entry (Syn.shift A) (var 0) ≐ zero)) : Γ ⊢[PRAAx] low F A d := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hl] using [subst_pairT]
  refine (tail_at _ _ _).eqTrans ?_
  ipra_cases lt_or_le (Syn.shift d) (var 0) as [late,early] with [hl]
  · exact mul_eq_zero_of_right ((h.allOpen.wk.wk.impE hl).impE late)
  · exact mul_eq_zero_of_left (sg_le early)

theorem mono (F A d e : PTm n) (h : Γ ⊢[PRAAx] low F A d) (leq : Γ ⊢[PRAAx] le d e) :
    Γ ⊢[PRAAx] low F A e := by
  refine degree _ _ _ ?_
  ipra_enter [hl,he] with [h,leq] using [subst_low]
  exact off _ _ _ _ h hl (lt_of_le_of_lt leq he)

theorem degree_basis (F i : PTm n) : Γ ⊢[PRAAx] low F (coordinateVector F i) i := by
  refine degree _ _ _ ?_
  ipra_enter [hl,hi] using [subst_coordinateVector]
  exact (coordinate_vector_at _ _ _ hl).eqTrans (eqb_of_ne (.impI
    (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 hi.wk))))

#print axioms tail_at
#print axioms off
#print axioms degree
#print axioms mono
#print axioms degree_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
