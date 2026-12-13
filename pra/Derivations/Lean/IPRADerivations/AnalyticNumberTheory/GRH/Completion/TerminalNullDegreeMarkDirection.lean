import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousDirection

/-! Apply the divided-power transpose to arbitrary rational coefficient
programs. Only the target coefficient being read needs to be normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalNormalForm (wellFormed)
open MinorSubst (volume digitTotal sourcePullback directionTranspose directionWeights
  direction_transpose_range direction_kernel_transpose sourceWidth source_width_bound source_width_le
  trim_source_pullback source_weight_tail direction_dual direction_dual_entry
  linearApply subst_linearApply powerVector subst_powerVector)

variable {M : PRAModel} {x : M.V}

theorem same_part_iff (g : Generated M x) (F V : PTm 2) (y L m N U d J : PTm 1) :
    samePart F V y L m N U d J ∈ theory M x ↔
      ∀ z : PTm 1, let w := powerVector (succ d) z U;
        (part F y d N J (linearApply L w m N) ≐ part V y d U (pw (succ d) U) w) ∈ theory M x := by
  unfold samePart
  rw [all_iff g]
  simp only [Fm.subst_eq,subst_part,subst_linearApply,subst_powerVector,pw,subst_ap2,
    PTm.subst_succ,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]

theorem direction_compare (g : Generated M x) (Y G C m Q b d i J : PTm 1) (F V : PTm 2)
    (degree : (digitTotal (succ d) (slotCount Q b) i ≐ d) ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount Q b)) ∈ theory M x)
    (wf : wellFormed (inst2 V i (var 0)) ∈ theory M x)
    (agree : samePart F V (var 0) (directionTranspose Y G C m Q b) (slotCount Q b)
      (volume Q b m) (slotCount Q b) d (sourceWidth d (volume Q b m) J) ∈ theory M x) :
    (sourcePullback Y G C m Q b d i F J ≐ inst2 V i (var 0)) ∈ theory M x := by
  let U := volume Q b m
  let s := slotCount Q b
  let T := pw (succ d) s
  let K := sourceWidth d U J
  let L := directionTranspose Y G C m Q b
  have nil : Uses (theory M x) [] := by simp [Uses]
  have hk := close (maximal M x) nil (source_width_le d U J)
  have trim := trim_source_pullback g Y G C m Q b d i F K J hk (by
    intro _ _ j hj after
    have ctx := prepend degree (prepend hj (prepend after nil))
    exact close (maximal M x) ctx (source_weight_tail Y G C m Q b d i J j
      (item ctx 0) (item ctx 1) (item ctx 2)))
  have dual := direction_dual g Y G C m Q b d i K L s T (by
    intro _ _ j hj
    refine direction_dual_entry _ _ _ _ _ _ _ _ _ _ _ _ degree ?_
    intro _ _ dj
    have ctx := prepend hi (prepend hj (prepend degree (prepend dj nil)))
    exact close (maximal M x) ctx (congrFst (direction_kernel_transpose Y G C m Q b d i j
      (item ctx 0) (le_trans (item ctx 1) (source_width_bound d U J)) (item ctx 2) (item ctx 3))))
  let R := directionWeights Y G C m Q b d i
  have ctx := prepend trim (prepend hi (prepend degree (prepend dual (prepend agree (prepend wf nil)))))
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (dual_compare R F V (var 0) L s U s d K i
    (direction_transpose_range _ _ _ _ _ _) (item ctx 1) (item ctx 2) (item ctx 3)
    (item ctx 4) (item ctx 5)))

#print axioms same_part_iff
#print axioms direction_compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
