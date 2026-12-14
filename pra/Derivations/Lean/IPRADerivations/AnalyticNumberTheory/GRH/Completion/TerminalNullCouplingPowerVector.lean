import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationRing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandFold

/-! Append the selected term of a power to the product of all preceding vectors.
The high digit of each prefix selects the next vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open HeckeColengthResidueAlgebra (product_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_vector_fold (p F S H P W t o T k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] le one W)
    (size : Γ ⊢[PRAAx] count P ≐ W)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      entry (Syn.shift T) (Syn.shift o + var 0) ≐
        vector (Syn.shift P) (digit (Syn.shift W) (Syn.shift t) (Syn.shift o + var 0)))) :
    Γ ⊢[PRAAx] liftMul p F S H (vector (power p F S H P k) (rem (quo t (pw W o)) (pw W k)))
      (bandProduct p F S H T o) ≐ bandProduct p F S H T (o+k) := by
  ipra_induct_upto k using [subst_liftMul,subst_vector,subst_power,subst_bandProduct,rem,quo,pw]
  · have small := (div_mod_at (Γ := Γ) (x := quo t (pw W o)) (.eqRefl one)).andE₂
    have z := le_antisymm (Order.le_of_lt_succ small) (zero_le _)
    ipra_rw [add_zero,power_zero,pw_zero,z] using [subst_liftMul,subst_vector,subst_bandProduct,rem]
    refine (product_congr _ _ _ ?_ (.eqRefl _)).eqTrans (SlotEvaluation.unit_fold bandEntry p F S H o T hp hF)
    exact (congrSnd (initial_term p F S H)).eqTrans (snd_pair _ _)
  · ipra_step [ih,hv] with [hp,hF,hW,size] using [Fermat.subst_prime,subst_count,subst_liftMul,
      subst_vector,subst_power,subst_bandProduct,rem,quo,pw]
    ipra_scope v sh Δ shifting [p,F,S,H,P,W,t,o,T]
    have chosen := h.allOpen.wk.wk.impE hv
    have split := power_index_split W' t' o' v hW
    have len := (count_power (Γ := Δ) p' F' S' H' P' v).eqTrans (congrAp2 powF (.eqRefl v) size)
    have lo := lt_congr (.eqRefl _) len.eqSymm split.andE₂.andE₁
    have hi := lt_congr (.eqRefl _) size.eqSymm split.andE₂.andE₂
    have pos := split.andE₁.eqTrans (congrAdd (congrMul len.eqSymm (.eqRefl _)) (.eqRefl _))
    have term := product_vector p' F' S' H' _ _ _ _ lo hi
    ipra_rw [power_succ,pos,term,add_succ,band_product_succ] using [subst_liftMul,subst_vector,subst_bandProduct]
    refine (SlotEvaluation.assoc _ _ _ _ _ _ _ hp hF).eqTrans ?_
    exact (product_congr _ _ _ chosen.eqSymm ih).eqTrans (lift_comm _ _ _ _ _ _ hp hF)

#print axioms power_vector_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
