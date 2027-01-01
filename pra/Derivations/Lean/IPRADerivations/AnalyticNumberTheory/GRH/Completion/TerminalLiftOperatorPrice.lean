import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorLogarithm
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOperator

/-! # From a diagram price to the quoted operator bound at each lift

The squared gain consumes twice the uniform allowance plus the price
of the current row diagram at scale D. Converting to scale J leaves
one unit for the exponential ceiling, independently of the class data. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianMatrixEnergy (squaredGain squaredGain_ceiling)
open RationalLogarithmRate (under under_scaled)
open TerminalGramProducer (ratio)
open TerminalLiftDiagram (terms)
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftTuple (count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m r W J D X Y : PTm n}

def edgeCost (l W D y : PTm n) := inst2 terms l y + D*(two*pw W (num 50))

ipra_subst edgeCost

theorem edge_price (l y e : PTm n) (hJ : Γ ⊢[PRAAx] le one J) (hD : Γ ⊢[PRAAx] le one D)
    (price : Γ ⊢[PRAAx] under X Y D (ZT.ofNat (edgeCost l W D y))) :
    Γ ⊢[PRAAx] under X Y J (rates.val l (packed W J D y e) - ZT.ofNat one) := by
  have room := TerminalLiftScaledRows.above (fstB terms) l W J D (pairT y e) hD
  ipra_rw [entry l y e] at room
  refine under_scaled hD hJ price ?_
  have rate : rates.val l (packed W J D y e) =
      ZT.ofNat (inst2 (TerminalLiftScaledRows.body (fstB terms)) l
        (TerminalLiftScaledRows.input W J D (pairT y e))) := by
    simp only [rates,ZB.val,ZB.ofNat,inst2,PTm.subst_zero]
    rfl
  rw [rate]
  unfold edgeCost
  ipra_zle sl room

theorem squaredGain_quote (l y e : PTm n) (hJ : Γ ⊢[PRAAx] le one J) (hD : Γ ⊢[PRAAx] le one D)
    (gain : Γ ⊢[PRAAx] squaredGain A m r (ratio X Y))
    (price : Γ ⊢[PRAAx] under X Y D (ZT.ofNat (edgeCost l W D y))) :
    let u := packed W J D y e
    Γ ⊢[PRAAx] squaredGain A m r (ratio (quoteNum rates l J u) (quoteDen rates l J u)) :=
  squaredGain_ceiling hJ gain (edge_price l y e hJ hD price)

namespace Family

/-- Supply the edge component of `operatorTail`. The rational majorant
can vary with both the class tuple and the lift. -/
theorem quoted_edges {M : PRAModel} {z : M.V}
    (P : Program) (x k W J D y e : PTm 1)
    (hJ : le one J ∈ theory M z) (hD : le one D ∈ theory M z)
    (priced : ∀ p, lt p (count P.radix x k) ∈ theory M z → ∀ l, lt l k ∈ theory M z →
      ∃ X Y, squaredGain (P.matrix P.jet x p l) (P.width x (succ l)) (P.width x l)
        (ratio X Y) ∈ theory M z ∧ under X Y D (ZT.ofNat (edgeCost l W D y)) ∈ theory M z) :
    let u := packed W J D y e
    ∀ p, lt p (count P.radix x k) ∈ theory M z → ∀ l, lt l k ∈ theory M z →
      squaredGain (P.matrix P.jet x p l) (P.width x (succ l)) (P.width x l)
        (ratio (quoteNum rates l J u) (quoteDen rates l J u)) ∈ theory M z := by
  intro u p hp l hl
  obtain ⟨X,Y,gain,price⟩ := priced p hp l hl
  exact ipra_fact [hJ,hD,gain,price] => squaredGain_quote l y e hJ hD gain price

#print axioms edge_price
#print axioms squaredGain_quote
#print axioms quoted_edges

end Family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload
