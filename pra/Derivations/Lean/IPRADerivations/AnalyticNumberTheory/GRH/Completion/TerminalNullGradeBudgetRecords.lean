import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetBill

/-! An exact grade identity for a live monomial of the complete
record stack. Both the coefficients and the selector lists are the original ones. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSource (records subst_records record_at repeatSite sites subst_sites sites_succ
  targets subst_targets targets_succ width subst_width width_succ width_zero)
open MinorSite (count subst_count)
open MinorAxis (vField sField subst_vField subst_sField)
open MinorBudget (detBody chargeBody localSum siteBody site_at bounded_layout records_layout)
open MinorAxis (setup subst_setup)
open TerminalFillingSupportTrace (coefficientSupported subst_coefficientSupported)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def live (T D Q b e : PTm n) :=
  coefficientSupported (slotFilling b (sites T D Q) (targets T D Q) (width D Q))
    (succ (MinorSource.degree T D Q)) (width D Q) e
ipra_subst live [MinorSource.subst_degree]

theorem stack_total (R W I L D E V G C m Q b N k : PTm n)
    (hb : Γ ⊢[PRAAx] le b N) (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hk : Γ ⊢[PRAAx] le k Q) :
    Γ ⊢[PRAAx] stacked R W I L (records D E V G C m Q b) D k ≐ bill R W I L D V Q N k := by
  ipra_induct_upto k using [subst_stacked,subst_records,subst_bill]
  · exact (stack_zero _ _ _ _ _ _).eqTrans (bill_zero _ _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hs] with [hb,shape,hk] using [subst_stacked,subst_records,subst_bill,subst_setup]
    have lt := lt_of_lt_of_le hs hk
    have slots := records_layout _ _ _ _ _ _ _ _ _ shape lt
    refine (stack_record _ _ _ _ _ _ _ _ _ _ _ _ _ lt).eqTrans ?_
    exact (congrAdd ih (.eqRefl _)).eqTrans
      (bill_succ _ _ _ _ _ _ _ _ _ lt (bounded_layout _ _ _ _ _ _ slots hb)).eqSymm

theorem record_charge (R W I L D E V G C m Q b N e : PTm n)
    (hb : Γ ⊢[PRAAx] le b N) (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q) :
    let T := records D E V G C m Q b
    (Γ ⊢[PRAAx] live T D Q b e) →
    (Γ ⊢[PRAAx] chargeAt Q b R W I L (MinorSource.degree T D Q) e ≐ bill R W I L D V Q N Q) := by
  intro T h
  have layout := MinorSource.coherent_layout T D zero Q _ G C m b shape
    (MinorSource.addressed_coherent T D zero Q G C m b (MinorSource.records_addressed _ _ _ _ _ _ _ _))
  exact (supported _ _ _ _ _ _ _ _ _ _ layout h).eqTrans
    (stack_total _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb shape (le_refl _))

#print axioms stack_total
#print axioms record_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
