import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnJet

/-! Trace the determinant labels to bound both the address and degree of every live slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (substituted_exponent_bound)
open SourceCoefficientReductionPivotDigits (supported_counts trace_labels_bound_of_columns)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open GaussianRationalHorner (qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slot_radix (Q N S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (live : Γ ⊢[PRAAx] neg (TerminalJetDivisibility.coefficient (slotFilling N S V r) r
      (traceHeightSum V r r) i ≐ qzero)) :
    let d := traceHeightSum V r r
    let U := slotCount Q N
    Γ ⊢[PRAAx] lt i (pw (succ d) U) ⋏ (MinorSubst.digitTotal (succ d) U i ≐ d) := by
  intro d U
  let F := slotFilling N S V r
  have labels := slot_labels Q N S V r layout
  have boxes := slot_boxes (Γ := Γ) N S V r
  have radix := le_congr (.eqRefl _) boxes (le_refl _)
  have counts := supported_counts F r i U d live (trace_labels_bound_of_columns _ _ _ _ _ labels)
  have small := le_congr counts.andE₂.eqSymm (.eqRefl _) radix
  exact .andI (lt_congr counts.andE₁ (.eqRefl _) (substituted_exponent_bound _ d U small))
    ((TerminalJetDivisibility.filling_degree F r i U d live labels radix).eqTrans boxes)

#print axioms slot_radix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
