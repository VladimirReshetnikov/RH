import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMatrixFitBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryEquality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryReference

/-! # Comparing two completions of primary samples

Both sides select their supplementary columns using the same pivot
calculation. It suffices to compare the original primary samples.
The error bound and its denominator are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 90000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open TerminalLatticeSample (fits fit_of_blocks fit_of_prefix)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u v : ColumnChoices) (q : Request)

theorem pivot_comparison (left : Bool) (b A B N r F J μ ν i t E R : PTm 1)
    (d : TraceData 1) (y y' : PoolSide)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (dims : targetShape q b d)
    (hm : le one d.rows ∈ theory M z) (hi : lt i d.degree ∈ theory M z)
    (ht : lt t d.degree ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hk : le d.columns N ∈ theory M z) (hR : le one R ∈ theory M z)
    (lu : u.inRange b r d y M z) (lv : v.inRange b r d y' M z) :
    let X := u.primaryReference q b r F J μ i d y
    let X' := v.primaryReference q b r F J ν t d y'
    let T := u.pivotReference q b A B N r r F J μ i d y
    let Y := v.pivotReference q b A B N r r F J ν t d y'
    fits left X X' (d.rows*d.classes) r E R ∈ theory M z →
    fits left T Y (d.rows*d.classes) d.columns E R ∈ theory M z := by
  intro X X' T Y h
  refine fit_of_prefix left T Y d.rows d.classes d.columns r E R gen hm hR ?_ ?_
  · refine fit_of_blocks left T Y X X' d.rows d.classes r gen hm h ?_
    intro p l j hp hl hj
    have hv := ipra_fact [hj,hr,hk] => le_trans hj (le_trans hr hk)
    exact ⟨u.primary_reference_at q b A B N r r F J μ i d y gen hx cover dims.1 lu hi hp hl hr hv hj,
      v.primary_reference_at q b A B N r r F J ν t d y' gen hx cover dims.1 lv ht hp hl hr hv hj⟩
  · intro p l j hp hl hj ha
    exact u.auxiliary_agreement v q left b A B N r r F J μ ν i t d y y' gen hx cover dims hm hi ht
      hp hl hj (ipra_fact [hj,hk] => le_trans hj hk) ha

#print axioms pivot_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
