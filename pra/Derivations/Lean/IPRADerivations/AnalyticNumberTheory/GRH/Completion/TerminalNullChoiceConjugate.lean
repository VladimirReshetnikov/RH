import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceMatching

/-! The two changes of mark cancel for matching row profiles, leaving the
actual two neighbor charges bounded by the two diagram counts. Add this
price to the exact directed edge cost at any common neighbor scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conjugate_charges (M M' J r F K N G L P : PTm n)
    (same : Γ ⊢[PRAAx] matchingRows J r F K N G L P) :
    Γ ⊢[PRAAx] chargeTotal M M' F J r K N + chargeTotal M' M G J r L P ≐
      netTotal M F J r K N + netTotal M' G J r L P := by
  have left := charge_total (Γ := Γ) M M' F J r K N
  have right := charge_total (Γ := Γ) M' M G J r L P
  have equal := marked_match J r F K N G L P same
  ipra_lc natEq left + natEq right + 𝔞 (marked M')*natEq equal - 𝔞 (marked M)*natEq equal

theorem conjugate_bound (M M' J r F K N G L P : PTm n)
    (same : Γ ⊢[PRAAx] matchingRows J r F K N G L P)
    (left : Γ ⊢[PRAAx] filledDiagram F K N) (right : Γ ⊢[PRAAx] filledDiagram G L P) :
    Γ ⊢[PRAAx] le (chargeTotal M M' F J r K N + chargeTotal M' M G J r L P)
      (marked M*(singletons zero K N+r*lowColumns K N) +
        marked M'*(singletons zero L P+r*lowColumns L P)) :=
  le_congr (conjugate_charges M M' J r F K N G L P same).eqSymm (.eqRefl _)
    (Common.add_le_add (net_total_le M F J r K N left) (net_total_le M' G J r L P right))

theorem edge_and_neighbor (p j e R M M' J r F K G L N : PTm n) (he : Γ ⊢[PRAAx] le e j)
    (same : Γ ⊢[PRAAx] matchingRows J r F K N G L N)
    (left : Γ ⊢[PRAAx] filledDiagram F K N) (right : Γ ⊢[PRAAx] filledDiagram G L N) :
    let q := pw p e
    let a := oneAtSource q M M' K L N
    let b := lowAtSource q K L N
    Γ ⊢[PRAAx] le
      (sourceTotal (pw p (monus j e)) a b M K N + partnerTotal (pw p j) a b M' L N +
        R*(chargeTotal M M' F J r K N + chargeTotal M' M G J r L N))
      (pw p (monus j e)*deduction q M M' K L N +
        R*(marked M*(singletons zero K N+r*lowColumns K N) +
          marked M'*(singletons zero L N+r*lowColumns L N))) := by
  intro q a b
  exact Common.add_le_add (le_congr (edge_total p j e M M' K L N he).eqSymm (.eqRefl _) (le_refl _))
    (mul_le_mul_left _ (conjugate_bound M M' J r F K N G L N same left right))

#print axioms conjugate_charges
#print axioms conjugate_bound
#print axioms edge_and_neighbor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
