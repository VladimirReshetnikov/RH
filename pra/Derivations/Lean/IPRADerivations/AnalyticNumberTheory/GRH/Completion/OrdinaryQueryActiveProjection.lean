import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianFiberSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryPivots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightFibers
import IPRADerivations.Foundations.SequenceDefaults

/-! # Detecting a nonzero entry of the ordinary class projection

A common right translation preserves equality of lift labels. A nonzero
weighted sum of observations constant on those fibers therefore detects
a nonzero projected class at translation zero. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (move_congr move_zero)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_zero)
open GaussianGeneratedSum (nonzero_mask)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qmul qzero)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open PrincipalSlots (groupSize liftBody unitRow)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (subst_select)
open RationalGaussianEmbedding (embed_congr)

variable {M : PRAModel} {z : M.V} {b h x i j : PTm 1}

theorem dominatesAt.response_class_agree {L k : PTm 1} (hx : dominatesAt M z x)
    (cover : LiftCovered M z b x) (hh : lt h (rowCount b x) ∈ theory M z)
    (hs : lt (entry L k) (groupSize x) ∈ theory M z)
    (hi : lt i (groupSize x) ∈ theory M z) (hj : lt j (groupSize x) ∈ theory M z)
    (e : let F := liftBody b x h b (unitRow x)
         (inst2 F i (var 0) ≐ inst2 F j (var 0)) ∈ theory M z) :
    (responseClass b x b L h k i ≐ responseClass b x b L h k j) ∈ theory M z :=
  hx.lift_equal_right cover hh hi hj hs e

theorem dominatesAt.response_class_zero (hx : dominatesAt M z x)
    (hi : lt i (groupSize x) ∈ theory M z) :
    (responseClass b x b zero h zero i ≐ inst2 (liftBody b x h b (unitRow x)) i (var 0)) ∈
      theory M z := by
  unfold groupSize at hi
  ipra_derive [bd := hx.principal_parameters.1,hi]
  have e := (move_congr false _ _ _ _ i (entry_zero zero)).eqTrans
    (move_zero bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁ hi)
  exact congrInst2 _ e (.eqRefl _)

#print axioms dominatesAt.response_class_agree
#print axioms dominatesAt.response_class_zero

namespace TranslatedTable.ColumnChoices

theorem active_projection {f : PTm 2} {u : PTm 1} (gen : Generated M z)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z) (v : PTm 1 → PTm 1)
    (factor : ∀ i, lt i (groupSize (var 0)) ∈ theory M z →
      (inst2 f i u ≐ qmul (v i) (markedScalar (var 0) i)) ∈ theory M z)
    (agree : let F := liftBody b (var 0) h b (unitRow (var 0))
             ∀ i j, lt i (groupSize (var 0)) ∈ theory M z → lt j (groupSize (var 0)) ∈ theory M z →
               (inst2 F i (var 0) ≐ inst2 F j (var 0)) ∈ theory M z → (v i ≐ v j) ∈ theory M z)
    (nz : neg (sum f (groupSize (var 0)) u ≐ qzero) ∈ theory M z) :
    ∃ a, lt a (liftCount b (var 0)) ∈ theory M z ∧
      neg (recode (projectionEntry b h a) ≐ qzero) ∈ theory M z := by
  let x : PTm 1 := var 0
  let F := liftBody b x h b (unitRow x)
  obtain ⟨a,ha,live⟩ := nonzero_mask (F := F) (y := x) gen v (markedScalar x)
    (fun _ hi => cover.index_lt hh hi) factor agree nz
  refine ⟨a,ha,?_⟩
  have hs := ipra_fact [p := hx.group_size_pos] => lt_congr (entry_zero zero).eqSymm (.eqRefl _) p
  let g := classMask b x zero h zero a
  have nzg : neg (sum g (groupSize x) x ≐ qzero) ∈ theory M z := by
    refine live g x ?_
    intro i hi
    ipra_derive [mask := classMask_at zero a hx hh hs hi,e := hx.response_class_zero (b := b) (h := h) hi]
    refine mask.eqTrans ?_
    ipra_rw [e] using [subst_select,subst_eqb]
  have read : (sum g (groupSize x) x ≐ projectionEntry b h a) ∈ theory M z := by
    ipra_derive [e := classMask_projected zero hx hh hs ha]
    exact e.eqTrans (embed_congr (multiply_congr (.eqRefl _) (cell_congr (.eqRefl _) (entry_zero _) (.eqRefl _))))
  ipra_derive [nzg,read]
  refine .impI (nzg.wk.impE ?_)
  exact (recode_eq _ (sum_canonical _ _ _)).eqSymm.eqTrans ((recode_congr read.wk).eqTrans .hyp0)

#print axioms active_projection

end TranslatedTable.ColumnChoices
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
