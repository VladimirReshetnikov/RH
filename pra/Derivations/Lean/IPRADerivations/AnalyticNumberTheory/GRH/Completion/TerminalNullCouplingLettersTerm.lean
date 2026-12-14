import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLettersDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationSingle

/-! Evaluate the packed two-letter monomial on arbitrary input vectors.
The accumulated power absorbs the unit from reading the last letter. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem append_power_letter (p F S H X d U u v k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hu : Γ ⊢[PRAAx] lt u U) (hv : Γ ⊢[PRAAx] lt v U)
    (room : Γ ⊢[PRAAx] le (succ k) d)
    (prev : Γ ⊢[PRAAx] SlotEvaluation.term p F S H X (succ d) U (k * pw (succ d) u) ≐
      liftPower p F S H (entry X u) k) :
    Γ ⊢[PRAAx] SlotEvaluation.term p F S H X (succ d) U (letterIndex d u v k) ≐
      liftMul p F S H (liftPower p F S H (entry X u) k) (entry X v) := by
  have hd := le_trans (Common.one_le_succ _) room
  have first := letter_power_degree d U u k hu (le_trans (le_succ_self _) room)
  have last := MinorSubst.degree_word_power d U v hd hv
  have size := (congrAdd first.andE₂ last.andE₂).eqTrans (succ_eq_add_one k).eqSymm
  refine (SlotEvaluation.addresses p F S H X d U _ _ _ _ hp hF first.andE₁ last.andE₁
    (le_congr size.eqSymm (.eqRefl _) room)).eqTrans ?_
  have read := SlotEvaluation.single p F S H X (succ d) U v hp hF (Order.succ_le_succ hd) hv
  refine (product_congr _ _ _ prev read).eqTrans ((SlotEvaluation.assoc p F S H _ _ _ hp hF).eqSymm.eqTrans ?_)
  exact product_congr _ _ _ ((lift_comm p F S H _ _ hp hF).eqTrans
    (SlotEvaluation.unit_fold (var 1) p F S H k (entry X u) hp hF)) (.eqRefl _)

theorem letter_power_term (p F S H X d U u k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hu : Γ ⊢[PRAAx] lt u U) (room : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] SlotEvaluation.term p F S H X (succ d) U (k * pw (succ d) u) ≐
      liftPower p F S H (entry X u) k := by
  ipra_induct_upto k using [SlotEvaluation.subst_term,subst_liftPower,subst_entry,pw]
  · refine (SlotEvaluation.term_congr _ _ _ _ _ _ _ (zero_mul _)).eqTrans ?_
    exact (SlotEvaluation.empty _ _ _ _ _ _ _ hp hF).eqTrans
      (product_fold_zero (var 1) _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hp,hF,hu,room] using
      [SlotEvaluation.subst_term,subst_liftPower,subst_entry,subst_prime,pw]
    ipra_scope j sh Δ shifting [p,F,S,H,X,d,U,u]
    refine (SlotEvaluation.term_congr _ _ _ _ _ _ _ (succ_mul _ _)).eqTrans ?_
    exact (append_power_letter p' F' S' H' X' d' U' u' u' j hp hF hu hu
      (le_trans hi room) ih).eqTrans (SlotEvaluation.power_next _ _ _ _ _ _).eqSymm

theorem letter_term (p F S H X d U u v k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hu : Γ ⊢[PRAAx] lt u U) (hv : Γ ⊢[PRAAx] lt v U)
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] SlotEvaluation.term p F S H X (succ d) U (letterIndex d u v k) ≐
      liftMul p F S H (liftPower p F S H (entry X u) k) (entry X v) :=
  append_power_letter p F S H X d U u v k hp hF hu hv room
    (letter_power_term _ _ _ _ _ _ _ _ _ hp hF hu (le_trans (le_succ_self _) room))

#print axioms letter_power_term
#print axioms letter_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
