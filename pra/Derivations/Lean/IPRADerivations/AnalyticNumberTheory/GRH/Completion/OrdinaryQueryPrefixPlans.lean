import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolLabel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrefixReadings

/-! # Ordinary RH using comparisons only at primary width

Keep the two primary choices independent. Complete both with the
supplementary pivots of the first right sample. The completed frame
determines the precision, but only the primary samples are compared. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ColumnChoices (candidates)
open GaussianRationalRankRowBound (rank_le_rows)
open OrdinaryMovingTrace (Frame)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (b J μ i : PTm 1)
  (f : Frame) (u v : ColumnChoices)

def leftPivots :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let X := a.rightPrimary b J μ i f v
  u.pivots q b X (candidates q b d.rows) (d.rows*d.classes) r r

def prefixTests (M : PRAModel) (z : M.V) :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let c := a.compileSquares q b f
  let l := a.leftPivots b J μ i f u v
  let w := a.rightPivots b J μ i f v
  let p := a.signedSquares q b f l w J
  let Y := a.rightFrame b J μ i f v
  let Ω := theory M z
  a.primaryConditions b J μ i f l v M z ∧
    ∃ E ν t, le (comparisonGrid p.left p.right d a.polynomial r Y E) ν ∈ Ω ∧
      lt t d.degree ∈ Ω ∧ u.prefixFits v q b r a.polynomial J μ i d c.left c.right ν t E
        (comparisonResolution p.left p.right d a.polynomial r Y E) Ω

theorem label_of_prefix (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (h : a.prefixTests b J μ i f u v M z) :
    a.labelTests b J μ i f (a.leftPivots b J μ i f u v) v M z := by
  let q := rankRequest
  let d := a.rows q b
  let N := d.rows*d.classes
  let r := a.rank q b
  let X := a.rightPrimary b J μ i f v
  let Y := a.rightFrame b J μ i f v
  let B := candidates q b d.rows
  let c := a.compileSquares q b f
  let l := a.leftPivots b J μ i f u v
  let w := a.rightPivots b J μ i f v
  let p := a.signedSquares q b f l w J
  refine ⟨h.1,?_⟩
  obtain ⟨⟨_,_,_,_,_,_,checks,hi,full,_⟩,E,ν,t,fine,ht,near⟩ := h
  let R := comparisonResolution p.left p.right d a.polynomial r Y E
  have rankY := (a.right_frame_rank b J μ i f l v gen hx cover hi full checks).2
  have hk := ipra_fact [rankY] => le_congr rankY (.eqRefl _) (rank_le_rows Y N d.columns)
  have hr := a.rank_fits b hx
  have hv := ipra_fact [hr,hk] => le_trans hr hk
  obtain ⟨left,right⟩ := a.square_ranges b J f l w hx cover checks
  have lu := u.range_of_pivots q b X B N r r d c.left hr hv left
  have lv := v.range_of_pivots q b X B N r r d c.right hr hv right
  have hR : le one R ∈ theory M z :=
    of_derivation .nil (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have pair := u.pair_of_prefix v q b r a.polynomial J μ i d c.left c.right ν t E R gen hx cover
    ⟨rfl,rfl,rfl,rfl⟩ (of_derivation .nil (a.rows_positive q b)) hi ht hr hk hR lu lv near
  have rd : p.rows q b = d := by simp only [p,signedSquares,d,rows,initial,profile,seed]
  have rk : p.rank q b = r := by simp only [p,signedSquares,r,rank,initial,profile,seed]
  have poly : p.polynomial = a.polynomial := by simp only [p,signedSquares]
  have read : TerminalLatticeSample.pairFits (sampleTrace p.left p.right d a.polynomial r ν)
      r t Y E R ∈ theory M z := by
    rw [a.left_signed q b f l w J,a.right_signed q b f l w J]
    exact pair
  have goal : p.reads b Y (theory M z) := by
    unfold reads
    rw [rd,rk,poly]
    exact ⟨E,ν,t,fine,ht,read⟩
  exact goal

#print axioms label_of_prefix

end PoolPlan

theorem rh_of_prefix_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J μ i : PTm 1) (f : Frame) (u v : ColumnChoices),
          a.prefixTests b J μ i f u v M z) : RHDerivable := by
  apply rh_of_label_plans
  intro M z gen hx b hb cover
  obtain ⟨a,J,μ,i,f,u,v,h⟩ := plans M z gen hx b hb cover
  exact ⟨a,J,μ,i,f,a.leftPivots b J μ i f u v,v,a.label_of_prefix b J μ i f u v gen hx cover h⟩

#print axioms rh_of_prefix_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
