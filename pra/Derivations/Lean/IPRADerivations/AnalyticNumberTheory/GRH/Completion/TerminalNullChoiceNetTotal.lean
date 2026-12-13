import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceTotal

/-! The h-th entry of F is the list of filled columns of height h. Their
number is the h-th entry of K. The same marked list J is used at every
height, with repeated row indices allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def filledDiagram (F K N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ filled (entry (Syn.shift F) (var 0)) (var 0)
    (entry (Syn.shift K) (var 0)))

ipra_subst filledDiagram [subst_up_shift', Syn.up]

def netTotalBody : PTm 2 :=
  let z := var 1
  let h := var 0
  let F := fstT (sndT z)
  let J := fstT (sndT (sndT z))
  let t := sndT (sndT (sndT z))
  netHeight (fstT z) (entry F h) J (fstT t) h (entry (sndT t) h)

def netTotal (M F J r K N : PTm n) :=
  ap2 (sumF netTotalBody) N (data M F J r K)

ipra_subst netTotal

theorem net_total_at (M F J r K h : PTm n) :
    Γ ⊢[PRAAx] inst2 netTotalBody h (data M F J r K) ≐
      netHeight M (entry F h) J r h (entry K h) := by
  ipra_eval [netTotalBody,data]

theorem net_total_le (M F J r K N : PTm n) (distinct : Γ ⊢[PRAAx] filledDiagram F K N) :
    Γ ⊢[PRAAx] le (netTotal M F J r K N)
      (marked M*(singletons zero K N+r*lowColumns K N)) := by
  unfold netTotal singletons lowColumns
  ipra_sum_lin on N [hi] using [subst_data,subst_marked]
  ipra_scope h sh Δ shifting [M,F,J,r,K]
  rw [low_at]
  ipra_rw [net_total_at,singleton_at]
  unfold singleton
  ipra_rw [eqb_of_eq (.eqRefl zero)]
  have col := net_height_le M' (entry F' h) J' r' h (entry K' h) (distinct.allOpen.wk.impE hi)
  exact le_congr (.eqRefl _) (by dsimp only [M',K',h,r',Syn.shift]; ipra_ring) col

#print axioms net_total_at
#print axioms net_total_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
