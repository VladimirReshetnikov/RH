import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelTests

/-! # Tuple indices in an observation with generator data

The count, initial digit and packed edges are read at the original
external input. Changing the sample or packet data leaves all three
unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Foundations.FamilyComposition
  (atPoint count_at_point digit_at_point edge_at_point)
open TerminalLiftTuple (count digit edge)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem label_indices (R : PTm 2) (d : Data n) (A T t a W J D y l j h U v m p i : PTm n) :
    let z := observationInput t a W J D y l j h U (info d A T v)
    Γ ⊢[PRAAx] count (labelReader R) z m ≐ count R v m ⋏
      digit (labelReader R) z p zero ≐ digit R v p zero ⋏
      edge (labelReader R) z p i ≐ edge R v p i := by
  have data := info_parameter (Γ := Γ) d A T v
  have payload := tuple_parameter (Γ := Γ) t a W J D y l j h U (info d A T v)
  let r := atPoint R infoParameter
  exact ipra_and [
    (count_at_point r _ m payload).eqTrans (count_at_point R _ m data),
    (digit_at_point r _ p zero payload).eqTrans (digit_at_point R _ p zero data),
    (edge_at_point r _ p i payload).eqTrans (edge_at_point R _ p i data)]

#print axioms label_indices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
