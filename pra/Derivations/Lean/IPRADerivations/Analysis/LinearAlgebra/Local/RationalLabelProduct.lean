import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairLabels
import IPRADerivations.Foundations.GeneratedModels.BoundedConnectives

/-! # Reading the label of a product after reduction

A product of labeled columns need not itself have a stored label.
Apply the principal relation with its reduced companion. The
companion has small index, so the stored label is available. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff bounded_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerRect)
open RationalIntegralRepresentation (norm goodClean)
open RationalMatrixAlgebra (matEq matEq_refl)
open RationalShortMultiple (coefficient vector)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {M : PRAModel} {x : M.V} {E e m C d y : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.product (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) {r s X Y i j t β : PTm 1}
    (left : T r X i) (right : T s Y j)
    (index : (r*s ≐ t) ∈ theory M x)
    (product : matEq (algMul E m X Y) β m one ∈ theory M x)
    (ib : integerRect β m one ∈ theory M x) (clean : goodClean E m β t C ∈ theory M x) :
    let z := output E m C β t
    lt z (size m C) ∈ theory M x ∧ (inst2 f z y ≐ inst3 g i j y) ∈ theory M x := by
  intro z
  let L := regRep E m β
  let Z := coefficient L m t
  let k := reduced E m β t
  have sol : (integerRect Z m one ⋏ good k (norm E m Z) ⋏ le k C ⋏
      principalRelation E m β t Z k (vector L m t) (quo (norm E m β) t)) ∈ theory M x := by
    ipra_derive [field := h.field,base := h.base,hm := h.pos,cap := h.entries,
      small := h.room,ib,clean]
    exact output_relation field base hm cap small ib clean
  have stored := labels.stored (t := k) (X := Z) h sol.1 sol.2.1 sol.2.2.1
  exact ⟨stored.1,labels.principal (t := t) (β := β) (W := vector L m t)
    (u := quo (norm E m β) t) left right stored.2 index product sol.2.2.2⟩

theorem PairLabels.respects_table (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) : respects f g E e m C y ∈ theory M x := by
  let N := size m C
  unfold respects
  refine (bounded_test_iff M x _ ?_ N).mpr ?_
  · unfold labelRow
    refine .all (size (Syn.shift m) (Syn.shift C)) (.qf ?_)
    trivial
  intro a ha
  simp only [subst_labelRow,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  unfold labelRow
  refine (bounded_iff M x _ ?_ N).mpr ?_
  · trivial
  intro b hb
  simp only [Fm.subst_eq,subst_inst2,subst_inst3,subst_combineAt,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  let β := combined E e m C a b
  let t := joint E m C a b
  have clean : (integerRect β m one ⋏ goodClean E m β t C) ∈ theory M x := by
    ipra_derive [field := h.field,base := h.base,ie := h.unit,hm := h.pos,hC := h.two_le]
    exact combine a b field.andE₁.andE₁ base ie hm hC
  have idx : (t ≐ t) ∈ theory M x := by ipra_derive []; exact .eqRefl _
  have prod : matEq β β m one ∈ theory M x := by ipra_derive []; exact matEq_refl _ _ _
  exact (labels.product (t := t) (β := β) h (labels.read a ha) (labels.read b hb) idx prod clean.1 clean.2).2

#print axioms PairLabels.product
#print axioms PairLabels.respects_table

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
