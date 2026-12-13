import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransportMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowSelected

/-! Use the actual first network matrix in the selected product, with
the ambient rank and height bounds. A preserving family of matrices
at the live heights yields exactly that same product. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalSourceFamilyTable (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace FrameData

variable (a : FrameData n) (H i : PTm n)
    (valid : Γ ⊢[PRAAx] a.family.valid) (hi : Γ ⊢[PRAAx] lt i a.family.size)
    (hm : Γ ⊢[PRAAx] le a.family.rank a.m)
    (hN : Γ ⊢[PRAAx] le (horizon a.family.shape) a.N) (hQ : Γ ⊢[PRAAx] le one a.Q)

include valid hi hm hN hQ

theorem first_product :
    let f := a.family
    let R := markedSourceRows f.diagram f.marking f.fibres f.count i
    Γ ⊢[PRAAx] directionProduct a.p a.degree a.S H (entry a.directions zero) (f.filling i) R f.count ≐
      a.selectedProduct H i :=
  marked_product_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid (a.family.marking_valid valid) hi
    (a.first_rectangle hm hN hQ)

theorem first_transport (V : PTm n)
    (same : Γ ⊢[PRAAx] selectorsPreserved a.p a.degree a.S H V (entry a.directions zero) a.m a.N) :
    let f := a.family
    let R := markedSourceRows f.diagram f.marking f.fibres f.count i
    Γ ⊢[PRAAx] variableDirectionProduct a.p a.degree a.S H V (f.filling i) R f.count ≐
      directionProduct a.p a.degree a.S H (entry a.directions zero) (f.filling i) R f.count :=
  (marked_transport_directions a.p a.degree a.S H V _ _ _ _ _ _ _ _ _ i
    valid (a.family.marking_valid valid) hi (a.first_selectors H V hm hN hQ same)).eqTrans
      (a.first_product H i valid hi hm hN hQ).eqSymm

end FrameData

#print axioms FrameData.first_product
#print axioms FrameData.first_transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
