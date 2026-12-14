import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldCount

/-! In a power of a sparse polynomial, the label is the sum of the labels selected by the successive digits of the term index. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open TerminalFillingKronecker (totalDegree)

theorem power_label_fold (p F S H P W t o Y k : PTm n) (hW : Γ ⊢[PRAAx] le one W)
    (size : Γ ⊢[PRAAx] count P ≐ W)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      entry (Syn.shift Y) (var 0) ≐ exponent (Syn.shift P)
        (digit (Syn.shift W) (Syn.shift t) (Syn.shift o + var 0)))) :
    Γ ⊢[PRAAx] exponent (power p F S H P k) (rem (quo t (pw W o)) (pw W k)) ≐
      totalDegree Y k := by
  ipra_induct_upto k using [subst_exponent,subst_power,totalDegree,rem,quo,pw]
  · ipra_rw [power_zero,pw_zero,Euler.rem_one,degree_zero] using [subst_exponent,rem]
    exact (congrFst (initial_term _ _ _ _)).eqTrans (fst_pair _ _)
  · ipra_step [ih,hv] with [hW,size] using [subst_exponent,subst_power,subst_count,totalDegree,rem,quo,pw]
    ipra_scope v sh Δ shifting [p,F,S,H,P,W,t,o,Y]
    have label := h.allOpen.wk.wk.impE hv
    have split := power_index_split W' t' o' v hW
    have width := (count_power p' F' S' H' P' v).eqTrans (congrAp2 powF (.eqRefl v) size)
    have index := split.andE₁.eqTrans (congrAdd (congrMul width.eqSymm (.eqRefl _)) (.eqRefl _))
    have lo := lt_congr (.eqRefl _) width.eqSymm split.andE₂.andE₁
    have hi := lt_congr (.eqRefl _) size.eqSymm split.andE₂.andE₂
    ipra_rw [power_succ,index,degree_succ] using [subst_exponent]
    exact (product_exponent _ _ _ _ _ _ _ _ lo hi).eqTrans
      ((add_comm _ _).eqTrans (congrAdd ih label.eqSymm))

#print axioms power_label_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
