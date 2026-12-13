import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgeTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceConjugate

/-! The two addresses of a directed edge contribute exactly its cleared
deduction to the two endpoint sums. At these same addresses one may add
the neighbor charges of matching fillings and pay them by their diagrams. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open TerminalNullChoice (oneAtSource lowAtSource sourceTotal partnerTotal source_total_at partner_total_at
  subst_oneAtSource subst_lowAtSource subst_sourceTotal subst_partnerTotal)
open TerminalNullChoice (data subst_data edge_total deduction)
open TerminalNullChoice (matchingRows filledDiagram chargeTotal marked singletons lowColumns conjugate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def incidentAt (p J M K Ms Ks T E N u : PTm n) :=
  inst2 (pB feeMatrix) u (pairT N (edgeData p J M K Ms Ks T E N))

ipra_subst incidentAt [subst_inst2,subst_edgeData]

def edgeRecord (Ms Ks E u e M K : PTm n) :=
  (entry E u ≐ e) ⋏ (entry Ms u ≐ M) ⋏ (entry Ks u ≐ K)

ipra_subst edgeRecord

theorem source_incident (p J M K Ms Ks T E N u e M' K' : PTm n)
    (record : Γ ⊢[PRAAx] edgeRecord Ms Ks E u e M' K')
    (src : Γ ⊢[PRAAx] entry T u ≐ zero) :
    Γ ⊢[PRAAx] incidentAt p J M K Ms Ks T E N u ≐ sourceBill p J e M M' K K' N := by
  unfold incidentAt
  ipra_rw [incident_bill_at,record.andE₁,record.andE₂.andE₁,record.andE₂.andE₂] using [subst_selectedBill]
  exact sel_one (eqb_of_eq src)

theorem partner_incident (p J M K Ms Ks T E N u e M' K' : PTm n)
    (record : Γ ⊢[PRAAx] edgeRecord Ms Ks E u e M' K')
    (dst : Γ ⊢[PRAAx] neg (entry T u ≐ zero)) :
    Γ ⊢[PRAAx] incidentAt p J M K Ms Ks T E N u ≐ partnerBill p J e M' M K' K N := by
  unfold incidentAt
  ipra_rw [incident_bill_at,record.andE₁,record.andE₂.andE₁,record.andE₂.andE₂] using [subst_selectedBill]
  exact sel_zero (eqb_of_ne dst)

variable (p J e M M' K K' N Ms Ks T E u Ms' Ks' T' E' u' : PTm n)
    (he : Γ ⊢[PRAAx] le e J)
    (a : Γ ⊢[PRAAx] edgeRecord Ms Ks E u e M' K') (src : Γ ⊢[PRAAx] entry T u ≐ zero)
    (b : Γ ⊢[PRAAx] edgeRecord Ms' Ks' E' u' e M K) (dst : Γ ⊢[PRAAx] neg (entry T' u' ≐ zero))

include he a src b dst

theorem paired_incident :
    Γ ⊢[PRAAx] incidentAt p J M K Ms Ks T E N u + incidentAt p J M' K' Ms' Ks' T' E' N u' ≐
      pw p (monus J e)*deduction (pw p e) M M' K K' N :=
  (congrAdd (source_incident _ _ _ _ _ _ _ _ _ _ _ _ _ a src)
    (partner_incident _ _ _ _ _ _ _ _ _ _ _ _ _ b dst)).eqTrans (bill_pair _ _ _ _ _ _ _ _ he)

theorem paired_incident_neighbor (R I r F G : PTm n)
    (same : Γ ⊢[PRAAx] matchingRows I r F K N G K' N)
    (left : Γ ⊢[PRAAx] filledDiagram F K N) (right : Γ ⊢[PRAAx] filledDiagram G K' N) :
    Γ ⊢[PRAAx] le
      (incidentAt p J M K Ms Ks T E N u + incidentAt p J M' K' Ms' Ks' T' E' N u' +
        R*(chargeTotal M M' F I r K N + chargeTotal M' M G I r K' N))
      (pw p (monus J e)*deduction (pw p e) M M' K K' N +
        R*(marked M*(singletons zero K N+r*lowColumns K N) +
          marked M'*(singletons zero K' N+r*lowColumns K' N))) := by
  have pay := paired_incident p J e M M' K K' N Ms Ks T E u Ms' Ks' T' E' u' he a src b dst
  exact Common.add_le_add (le_congr pay.eqSymm (.eqRefl _) (le_refl _))
    (mul_le_mul_left _ (conjugate_bound _ _ _ _ _ _ _ _ _ _ same left right))

#print axioms source_incident
#print axioms partner_incident
#print axioms paired_incident
#print axioms paired_incident_neighbor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
