import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReductionRelation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStoredShift
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Labeling integral columns with a distinguished norm factor

The finite reader f and operation g are arithmetic terms. The
meaning of a label on an arbitrary pair may instead be a relation
at a point of an arithmetic model. It need only respect square
congruences and the principal relation used in reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockTriangular (matAdd)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalIntegralRepresentation (norm goodClean)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

structure ReductionAt (M : PRAModel) (x : M.V) (E e m C d : PTm 1) : Prop where
  field : isRatField E e m ∈ theory M x
  base : integerBasis E m ∈ theory M x
  unit : integerRect e m one ∈ theory M x
  pos : le one m ∈ theory M x
  two_le : le two C ∈ theory M x
  entries : boundedEntries E m m d ∈ theory M x
  room : le (pw (m*m*d) m) C ∈ theory M x

structure PairLabels (M : PRAModel) (x : M.V) (E e m C : PTm 1)
    (f : PTm 2) (g : PTm 3) (y : PTm 1) (T : PTm 1 → PTm 1 → PTm 1 → Prop) : Prop where
  read : ∀ a, lt a (size m C) ∈ theory M x →
    T (accepted E m C a) (element E e m C a) (inst2 f a y)
  transport : ∀ {r s X Y i D : PTm 1}, (s ≐ r) ∈ theory M x →
    integerRect X m one ∈ theory M x → good r (norm E m X) ∈ theory M x →
    integerRect Y m one ∈ theory M x → good s (norm E m Y) ∈ theory M x →
    integerRect D m one ∈ theory M x →
    matEq Y (matAdd X (scaleMat (natCode (r*r)) D m one) m one) m one ∈ theory M x →
    (T r X i ↔ T s Y i)
  principal : ∀ {r s X Y i j t β h Z k W u : PTm 1},
    T r X i → T s Y j → T h Z k →
    (r*s ≐ t) ∈ theory M x → matEq (algMul E m X Y) β m one ∈ theory M x →
    principalRelation E m β t Z h W u ∈ theory M x →
    (k ≐ inst3 g i j y) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e m C d t X y : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem ReductionAt.prepared (h : ReductionAt M x E e m C d) (a : PTm 1) :
    integerRect (element E e m C a) m one ∈ theory M x ∧
      goodClean E m (element E e m C a) (accepted E m C a) C ∈ theory M x := by
  change (integerRect (element E e m C a) m one ⋏
    goodClean E m (element E e m C a) (accepted E m C a) C) ∈ theory M x
  ipra_derive [field := h.field,base := h.base,ie := h.unit,hm := h.pos,hC := h.two_le]
  exact prepare a field.andE₁.andE₁ base ie hm hC

theorem PairLabels.stored (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (ix : integerRect X m one ∈ theory M x)
    (ok : good t (norm E m X) ∈ theory M x) (cap : le t C ∈ theory M x) :
    let a := store m C t X
    lt a (size m C) ∈ theory M x ∧ T t X (inst2 f a y) := by
  intro a
  let D := storeDelta e m C t X
  have shifted : (lt a (size m C) ⋏ (accepted E m C a ≐ t) ⋏ integerRect D m one ⋏
      matEq (element E e m C a) (matAdd X (scaleMat (natCode (t*t)) D m one) m one) m one)
      ∈ theory M x := by
    ipra_derive [base := h.base,ie := h.unit,ix,hm := h.pos,hC := h.two_le,cap,ok]
    exact store_shift base ie ix hm hC cap ok
  have pair := h.prepared a
  have transfer := labels.transport (r := t) (s := accepted E m C a)
    (X := X) (Y := element E e m C a) (D := D) (i := inst2 f a y)
    shifted.2.1 ix ok pair.1 pair.2.1 shifted.2.2.1 shifted.2.2.2
  exact ⟨shifted.1,transfer.mpr (labels.read a shifted.1)⟩

#print axioms ReductionAt.prepared
#print axioms PairLabels.stored

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
