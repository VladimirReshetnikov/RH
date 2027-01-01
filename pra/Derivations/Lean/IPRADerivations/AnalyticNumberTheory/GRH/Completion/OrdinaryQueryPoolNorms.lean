import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolSchedule

/-! # The priced samples have the fixed determinant

The common grid covers the two mixed lists on each side and the pure
traces. The same observations therefore give the norm estimates and
the exact determinant used to set their price. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 104000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame rankCount)
open TerminalLatticeSource (integers gap_positive)
open TerminalLiftSamples (shortPair)
open TerminalRateBudget (rates)
open TerminalTraceOne (selectedBudget)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b extra refinement : PTm 1)

theorem precision_bound {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] lt two (a.requested q b extra) := by
  have gap := TerminalGeneratorGap.positive _ (gap_positive (Γ := Γ) a.polynomial (succ a.degreeIndex))
  have twice := le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two gap)
  exact le_trans (Common.succ_le_succ twice) (le_trans (le_add_right _ _)
    (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))))

theorem observed_value (hx : dominatesAt M z (var 0))
    (int : integers a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (valid : TerminalEulerRank.test a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (hr : le (a.rank q b) (a.rows q b).columns ∈ theory M z) :
    let r := a.rank q b
    ((a.sampled q b extra refinement).q r ≐ (a.input q b).field.q r) ∈ theory M z := by
  intro r
  refine (fixed_determinant a.left a.right (a.rows q b) a.polynomial r (a.requested q b extra)
    (a.mesh q b extra refinement) hx (of_derivation .nil (Common.one_le_succ a.degreeIndex))
    int valid hr (of_derivation .nil (a.precision_bound q b extra)) ?_ ?_ ?_).2
  · exact of_derivation .nil (le_trans (le_add_right _ _) (le_add_right _ _))
  · exact of_derivation .nil
      (le_trans (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_right _ _)))
  · exact of_derivation .nil
      (le_trans (le_add_left _ _) (le_trans (le_add_left _ _) (le_add_right _ _)))

def shortAt (M : PRAModel) (z : M.V) :=
  let r := a.rank q b
  let μ := a.mesh q b extra refinement
  let d := sampleTrace a.left a.right (a.rows q b) a.polynomial r μ
  shortPair M z d (a.heights q b) r (a.allowance q)

theorem observed_bounds (f : Frame) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) (var 0)) b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (int : integers a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (valid : TerminalEulerRank.test a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (hs : le one a.support ∈ theory M z)
    (short : a.shortAt q b extra refinement M z)
    (l : a.test q b extra refinement M z f a.left)
    (u : a.test q b extra refinement M z f a.right) :
    let g := a.sampled q b extra refinement
    let r := a.rank q b
    let p := a.charge q b
    g.norms r (rates (selectedBudget p r (a.budget q b)) p.H (g.auxiliary r)) ∈ theory M z := by
  intro g r p
  exact (framed_pair q a.grid a.powerIndex a.degreeIndex zero a.seed a.polynomial
    (a.demand q b) (a.extent q b) b extra refinement (a.allowance q) f a.left a.right gen hx occupied hN guard
    int valid hs short l u).2

#print axioms precision_bound
#print axioms observed_value
#print axioms observed_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
