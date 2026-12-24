import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabelProduct

/-! # A bounded companion to an arbitrary labeled pair

Put the unit in the first slot. The second column may be too large
to store, so interpolate it toward the unit to make its complementary
norm factor coprime to the factorial. The output is a bounded row
whose label is determined by the input and the stored unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good good_of_split)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerRect)
open RationalIntegralRepresentation (norm norm_unit adjust adjusted adjustDelta adjust_shift goodClean)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_left matMul_id_left)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul isRatAlg_leftUnit)

variable {M : PRAModel} {x : M.V} {E e m C d t X i y : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.stored_unit (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) :
    let o := store m C one e
    lt o (size m C) ∈ theory M x ∧ T one e (inst2 f o y) := by
  have ok : good one (norm E m e) ∈ theory M x := by
    ipra_derive [field := h.field,base := h.base,ie := h.unit]
    have unit := norm_unit field.andE₁.andE₁ base ie
    exact good_of_split (le_refl _) (le_refl one)
      (unit.eqTrans (Common.mul_one_right one).eqSymm) (coprime_one one)
  exact labels.stored h h.unit ok (by
    ipra_derive [hC := h.two_le]
    exact le_trans Common.one_le_two hC)

theorem PairLabels.clean_label (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (ix : integerRect X m one ∈ theory M x)
    (ok : good t (norm E m X) ∈ theory M x) (tag : T t X i) :
    let Y := adjust e m X t C
    integerRect Y m one ∈ theory M x ∧ goodClean E m Y t C ∈ theory M x ∧ T t Y i := by
  intro Y
  let D := adjustDelta e m X t C
  have clean : (integerRect Y m one ⋏ goodClean E m Y t C) ∈ theory M x := by
    ipra_derive [field := h.field,base := h.base,ie := h.unit,ix,hm := h.pos,hC := h.two_le,ok]
    exact adjusted field.andE₁.andE₁ base ie ix hm hC ok
  have shift : (integerRect D m one ⋏
      matEq Y (matAdd X (scaleMat (natCode (t*t)) D m one) m one) m one) ∈ theory M x := by
    ipra_derive [ie := h.unit,ix,hC := h.two_le]
    exact adjust_shift t ie ix hC
  have same : (t ≐ t) ∈ theory M x := by ipra_derive []; exact .eqRefl _
  exact ⟨clean.1,clean.2,(labels.transport (Y := Y) (D := D) (i := i)
    same ix ok clean.1 clean.2.1 shift.1 shift.2).mp tag⟩

theorem PairLabels.companion (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (ix : integerRect X m one ∈ theory M x)
    (ok : good t (norm E m X) ∈ theory M x) (tag : T t X i) :
    let o := store m C one e
    let z := output E m C (adjust e m X t C) t
    lt o (size m C) ∈ theory M x ∧ lt z (size m C) ∈ theory M x ∧
      (inst2 f z y ≐ inst3 g (inst2 f o y) i y) ∈ theory M x := by
  let Y := adjust e m X t C
  have unit := labels.stored_unit h
  obtain ⟨iy,clean,read⟩ := labels.clean_label h ix ok tag
  have index : (one*t ≐ t) ∈ theory M x := by ipra_derive []; ipra_ring
  have prod : matEq (algMul E m e Y) Y m one ∈ theory M x := by
    ipra_derive [field := h.field]
    exact matEq_trans (matMul_congr_left Y m m one (isRatAlg_leftUnit field.andE₁.andE₁))
      (matMul_id_left Y m one)
  exact ⟨unit.1,labels.product h unit.2 read index prod iy clean⟩

#print axioms PairLabels.stored_unit
#print axioms PairLabels.clean_label
#print axioms PairLabels.companion

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
