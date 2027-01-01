import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrefixComparison

/-! # Two comparisons at primary width give a common reference

The right primary matrix at the first observation is the target of
both tests. Use it also to compute the supplementary pivots. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 90000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open TerminalLatticeSample (fits pairFits)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u v : ColumnChoices) (q : Request) (b r F J μ i : PTm 1)
  (d : TraceData 1) (y y' : PoolSide)

def prefixFits (ν t E R : PTm 1) (Ω : Set (Fm PTm 1)) :=
  let X := v.primaryReference q b r F J μ i d y'
  let L := u.primaryReference q b r F J ν t d y
  let U := v.primaryReference q b r F J ν t d y'
  fits true L X (d.rows*d.classes) r E R ∈ Ω ∧ fits false U X (d.rows*d.classes) r E R ∈ Ω

theorem pair_of_prefix (ν t E R : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (dims : targetShape q b d)
    (hm : le one d.rows ∈ theory M z) (hi : lt i d.degree ∈ theory M z)
    (ht : lt t d.degree ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hk : le d.columns (d.rows*d.classes) ∈ theory M z) (hR : le one R ∈ theory M z)
    (lu : u.inRange b r d y M z) (lv : v.inRange b r d y' M z)
    (h : u.prefixFits v q b r F J μ i d y y' ν t E R (theory M z)) :
    let X := v.primaryReference q b r F J μ i d y'
    let B := candidates q b d.rows
    let N := d.rows*d.classes
    let l := u.pivots q b X B N r r
    let w := v.pivots q b X B N r r
    let a := (l.install q b r d y).withScalar q F J d.degree
    let a' := (w.install q b r d y').withScalar q F J d.degree
    let Y := v.pivotReference q b X B N r r F J μ i d y'
    pairFits (sampleTrace a a' d F r ν) r t Y E R ∈ theory M z := by
  intro X B N l w a a' Y
  have lhs := u.pivot_comparison v q true b X B N r F J ν μ t i E R d y y' gen hx cover dims
    hm ht hi hr hk hR lu lv h.1
  have rhs := v.pivot_comparison v q false b X B N r F J ν μ t i E R d y' y' gen hx cover dims
    hm ht hi hr hk hR lv lv h.2
  ipra_derive [lhs,rhs]
  exact .andI lhs rhs

#print axioms pair_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
