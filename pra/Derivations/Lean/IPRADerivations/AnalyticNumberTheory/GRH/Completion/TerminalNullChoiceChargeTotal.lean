import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceChargeColumn

/-! The charge applied to the filled diagram is the sum of the actual
neighborCharge terms. Its difference from netTotal is exactly the change
of mark times the number of boxes in the chosen rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)


variable {n : ℕ} {Γ : List (Fm PTm n)}

def markedHeightBody : PTm 2 :=
  let z := var 1
  let t := sndT (sndT z)
  markedRows (entry (fstT z) (var 0)) (fstT (sndT z)) (fstT t) (sndT t)

def chargeHeightBody : PTm 2 :=
  let z := var 1
  let F := fstT (sndT z)
  let J := fstT (sndT (sndT z))
  let t := sndT (sndT (sndT z))
  chargeColumn (fstT (fstT z)) (sndT (fstT z)) (entry F (var 0)) J (fstT t) (sndT t)

def markedHeight (F J r h κ : PTm n) :=
  ap2 (sumF markedHeightBody) κ (pairT F (pairT J (pairT r h)))

def chargeHeight (M M' F J r h κ : PTm n) :=
  ap2 (sumF chargeHeightBody) κ (heightData (pairT M M') F J r h)

ipra_subst markedHeight
ipra_subst chargeHeight

theorem marked_height_at (F J r h i : PTm n) :
    Γ ⊢[PRAAx] inst2 markedHeightBody i (pairT F (pairT J (pairT r h))) ≐
      markedRows (entry F i) J r h := by
  ipra_eval [markedHeightBody]

theorem charge_height_at (M M' F J r h i : PTm n) :
    Γ ⊢[PRAAx] inst2 chargeHeightBody i (heightData (pairT M M') F J r h) ≐
      chargeColumn M M' (entry F i) J r h := by
  ipra_eval [chargeHeightBody,heightData]

theorem charge_height (M M' F J r h κ : PTm n) :
    Γ ⊢[PRAAx] marked M*markedHeight F J r h κ + chargeHeight M M' F J r h κ ≐
      marked M'*markedHeight F J r h κ + netHeight M F J r h κ := by
  unfold markedHeight chargeHeight netHeight
  ipra_sum_lin on κ [_hi] using [subst_marked,subst_heightData]
  ipra_rw [marked_height_at,charge_height_at,net_height_at]
  exact charge_column _ _ _ _ _ _

def markedTotalBody : PTm 2 :=
  let z := var 1
  let h := var 0
  let t := sndT (sndT z)
  markedHeight (entry (fstT z) h) (fstT (sndT z)) (fstT t) h (entry (sndT t) h)

def chargeTotalBody : PTm 2 :=
  let z := var 1
  let h := var 0
  let F := fstT (sndT z)
  let J := fstT (sndT (sndT z))
  let t := sndT (sndT (sndT z))
  chargeHeight (fstT (fstT z)) (sndT (fstT z)) (entry F h) J (fstT t) h (entry (sndT t) h)

def markedTotal (F J r K N : PTm n) :=
  ap2 (sumF markedTotalBody) N (pairT F (pairT J (pairT r K)))

def chargeTotal (M M' F J r K N : PTm n) :=
  ap2 (sumF chargeTotalBody) N (data (pairT M M') F J r K)

ipra_subst markedTotal
ipra_subst chargeTotal

theorem marked_total_at (F J r K h : PTm n) :
    Γ ⊢[PRAAx] inst2 markedTotalBody h (pairT F (pairT J (pairT r K))) ≐
      markedHeight (entry F h) J r h (entry K h) := by
  ipra_eval [markedTotalBody]

theorem charge_total_at (M M' F J r K h : PTm n) :
    Γ ⊢[PRAAx] inst2 chargeTotalBody h (data (pairT M M') F J r K) ≐
      chargeHeight M M' (entry F h) J r h (entry K h) := by
  ipra_eval [chargeTotalBody,data]

theorem charge_total (M M' F J r K N : PTm n) :
    Γ ⊢[PRAAx] marked M*markedTotal F J r K N + chargeTotal M M' F J r K N ≐
      marked M'*markedTotal F J r K N + netTotal M F J r K N := by
  unfold markedTotal chargeTotal netTotal
  ipra_sum_lin on N [_hi] using [subst_marked,subst_data]
  ipra_rw [marked_total_at,charge_total_at,net_total_at]
  exact charge_height _ _ _ _ _ _ _

theorem charge_total_le (M M' F J r K N : PTm n) (distinct : Γ ⊢[PRAAx] filledDiagram F K N) :
    Γ ⊢[PRAAx] le (marked M*markedTotal F J r K N + chargeTotal M M' F J r K N)
      (marked M'*markedTotal F J r K N + marked M*(singletons zero K N+r*lowColumns K N)) :=
  le_congr (charge_total M M' F J r K N).eqSymm (.eqRefl _)
    (add_le_add_left _ (net_total_le M F J r K N distinct))

#print axioms marked_height_at
#print axioms charge_height_at
#print axioms charge_height
#print axioms marked_total_at
#print axioms charge_total_at
#print axioms charge_total
#print axioms charge_total_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
