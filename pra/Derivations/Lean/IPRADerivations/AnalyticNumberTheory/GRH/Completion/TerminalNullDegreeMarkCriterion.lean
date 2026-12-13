import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkFormula

/-! It suffices to compare block sums after weighting the four input
buffers. This test is independent of the target coefficient index. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (residue series)
open MinorSubst (volume digitTotal sourcePullback directionTranspose sourceWidth source_width_bound
  linearApply powerVector seriesCoefficients)

variable {M : PRAModel} {x : M.V}

def blocksAgree (Y G C m Q b d W A N J V X E h : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  let U := volume Q b m
  let s := slotCount Q b
  let L := directionTranspose Y G C m Q b
  ∀ z : PTm 1, let w := powerVector (succ d) z s;
    (evaluatedBlock W A N h d U (sourceWidth d U J) (linearApply L w s U) ≐
      evaluatedBlock V X E h d s (pw (succ d) s) w) ∈ Ω

theorem parts_of_blocks (Y G C m Q b d W A N J V X E h : PTm 1)
    (hw : rationalSupport W N d (volume Q b m) ∈ theory M x)
    (ha : rationalSupport A N d (volume Q b m) ∈ theory M x)
    (hv : rationalSupport V E d (slotCount Q b) ∈ theory M x)
    (hx : rationalSupport X E d (slotCount Q b) ∈ theory M x)
    (agree : blocksAgree Y G C m Q b d W A N J V X E h (theory M x)) :
    partsAgree Y G C m Q b d W A N J V X E h (theory M x) := by
  intro z
  let U := volume Q b m
  let s := slotCount Q b
  let w := powerVector (succ d) z s
  let v := linearApply (directionTranspose Y G C m Q b) w s U
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hw (prepend ha (prepend hv (prepend hx (prepend (agree z) nil))))
  apply close (maximal M x) ctx
  refine (marked_part_block W A N h d U (sourceWidth d U J) v (item ctx 0)
    (item ctx 1) (source_width_bound _ _ _)).eqTrans ?_
  exact (item ctx 4).eqTrans (marked_part_block V X E h d s (pw (succ d) s) w
    (item ctx 2) (item ctx 3) (le_refl _)).eqSymm

theorem series_of_blocks (g : Generated M x) (Y G C m Q b d i p D I W A N r H J V X E : PTm 1)
    (degree : (digitTotal (succ d) (slotCount Q b) i ≐ d) ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount Q b)) ∈ theory M x)
    (hw : rationalSupport W N d (volume Q b m) ∈ theory M x)
    (ha : rationalSupport A N d (volume Q b m) ∈ theory M x)
    (hv : rationalSupport V E d (slotCount Q b) ∈ theory M x)
    (hx : rationalSupport X E d (slotCount Q b) ∈ theory M x)
    (agree : ∀ h : PTm 1, lt h H ∈ theory M x → (residue p D I h ≐ r) ∈ theory M x →
      blocksAgree Y G C m Q b d W A N J V X E h (theory M x)) :
    (sourcePullback Y G C m Q b d i (slice (seriesCoefficients p D I W A N r H) d (volume Q b m)) J ≐
      series p D I V X E (readIndex d (slotCount Q b) i) r H) ∈ theory M x := by
  refine series_transpose g Y G C m Q b d i p D I W A N r H J V X E degree hi ?_
  intro h hh hr
  exact parts_of_blocks Y G C m Q b d W A N J V X E h hw ha hv hx (agree h hh hr)

#print axioms parts_of_blocks
#print axioms series_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
