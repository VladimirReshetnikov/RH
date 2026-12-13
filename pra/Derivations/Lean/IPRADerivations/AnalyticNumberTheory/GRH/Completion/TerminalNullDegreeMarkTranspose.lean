import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkDirection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkOrders

/-! Pointwise identities of the marked degree blocks of W A^h imply the
transpose identity at the selected coefficient of the finite exponential.
No upper bound on the degree of A^h is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalJetExponential (residue series)
open MinorSubst (volume digitTotal sourcePullback directionTranspose sourceWidth
  linearApply powerVector orderCoefficient seriesCoefficients)

variable {M : PRAModel} {x : M.V}

def markedPart (W A N h d U J w : PTm 1) :=
  part (slice (orderFamily W A N h) d U) (var 0) d U J w

def partsAgree (Y G C m Q b d W A N J V X E h : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  let U := volume Q b m
  let s := slotCount Q b
  let L := directionTranspose Y G C m Q b
  ∀ z : PTm 1, let w := powerVector (succ d) z s;
    (markedPart W A N h d U (sourceWidth d U J) (linearApply L w s U) ≐
      markedPart V X E h d s (pw (succ d) s) w) ∈ Ω

theorem order_transpose (g : Generated M x) (Y G C m Q b d i W A N J V X E h : PTm 1)
    (degree : (digitTotal (succ d) (slotCount Q b) i ≐ d) ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount Q b)) ∈ theory M x)
    (agree : partsAgree Y G C m Q b d W A N J V X E h (theory M x)) :
    (sourcePullback Y G C m Q b d i (slice (orderFamily W A N h) d (volume Q b m)) J ≐
      orderCoefficient V X E (readIndex d (slotCount Q b) i) h) ∈ theory M x := by
  let U := volume Q b m
  let s := slotCount Q b
  let R := slice (orderFamily W A N h) d U
  let S := slice (orderFamily V X E h) d s
  have nil : Uses (theory M x) [] := by simp [Uses]
  rw [← slice_order_at]
  refine direction_compare g Y G C m Q b d i J R S degree hi ?_ ?_
  · unfold S
    rw [slice_order_at]
    exact close (maximal M x) nil (RationalFiniteSum.sum_well_formed _ _ _)
  · exact (same_part_iff g R S _ _ _ _ _ _ _).mpr agree

theorem series_transpose (g : Generated M x) (Y G C m Q b d i p D I W A N r H J V X E : PTm 1)
    (degree : (digitTotal (succ d) (slotCount Q b) i ≐ d) ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount Q b)) ∈ theory M x)
    (agree : ∀ h : PTm 1, lt h H ∈ theory M x → (residue p D I h ≐ r) ∈ theory M x →
      partsAgree Y G C m Q b d W A N J V X E h (theory M x)) :
    (sourcePullback Y G C m Q b d i (slice (seriesCoefficients p D I W A N r H) d (volume Q b m)) J ≐
      series p D I V X E (readIndex d (slotCount Q b) i) r H) ∈ theory M x := by
  refine source_slice_series g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  intro h hh hr
  exact order_transpose g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ degree hi (agree h hh hr)

#print axioms order_transpose
#print axioms series_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
