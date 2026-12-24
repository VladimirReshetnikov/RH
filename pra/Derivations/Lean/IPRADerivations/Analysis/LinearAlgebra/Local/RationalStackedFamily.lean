import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareRecovery
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedLayout

/-! # All seed matrices from a single reconstruction -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalEmbeddedLength (entries)
open RationalIntegralBlocks (integerRect)
open RationalPairExchange (layouts layouts_at)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {n q G d s b t i j k l : PTm 1}
variable {p : OrderProgram} {X L R : PTm 1}

/-- One reconstruction witness on the original square matrix supplies
the recovery condition and all nonvanishing tests after permutation. -/
theorem PlaceRows.stacked.family (h : g.stacked M x n q G p.d)
    (dim : (p.d ≐ two*(n*q)) ∈ theory M x)
    (hn : le one n ∈ theory M x) (hq : le one q ∈ theory M x)
    (hr : le one R ∈ theory M x) (hf : le one (factor p.d p.D) ∈ theory M x)
    (ig : integerRect G p.d p.d ∈ theory M x) (cap : entries G p.d p.d L ∈ theory M x)
    (dec : SquareRecovery M x p G R) :
    g.recovers M x p n q R ∧ ∀ j, lt j q ∈ theory M x →
      PeakLayout M x g n q (inst2 (layouts G p.d n q) j (var 0))
        p.d (n*q) X L (pred n) j := by
  refine ⟨dec.recovers (h.covers dim hq),?_⟩
  intro j hj
  rw [layouts_at]
  exact h.peak_layout dim ig (dec.nonzero hr hf) cap
    (ipra_fact [hn] => Common.pred_lt (Common.pos_of_one_le hn)) hj

#print axioms PlaceRows.stacked.family

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
