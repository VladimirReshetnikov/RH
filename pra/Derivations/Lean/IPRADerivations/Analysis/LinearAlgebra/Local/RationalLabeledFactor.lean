import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGeneratorLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueProjector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabelProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStoredRelation

/-! # Labels on distinguished determinant factors

Keep the matrix, distinguished factor and label visible. The witness
columns may be different for a stored row, the unit, and a generator.
Only the proof of the product law needs to open these witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalIntegralRepresentation (normRelation primeIndex generator_relation unit_relation)
open RationalMatrixAlgebra (identityMat matMul)
open RationalResidueProjector (orthogonal)
open RationalStarAlgebraTraceForm (inRegAlg algCoords)

def LabeledFactor (M : PRAModel) (x : M.V) (q E e m : PTm 1)
    (T : PTm 1 → PTm 1 → PTm 1 → Prop) (A t i : PTm 1) : Prop :=
  ∃ X Y h u, normRelation q E e m A X Y t h u ∈ theory M x ∧ T h Y i

variable {M : PRAModel} {x : M.V} {q E e m C d y A B D : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.factor_product (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    {r s t i j k : PTm 1}
    (a : LabeledFactor M x q E e m T A r i) (b : LabeledFactor M x q E e m T B s j)
    (c : LabeledFactor M x q E e m T D t k)
    (parts : (r*s*t ≐ pw q m) ∈ theory M x)
    (div : orthogonal q (matMul A B m m m) D m ∈ theory M x) :
    (k ≐ inst3 g i j y) ∈ theory M x := by
  obtain ⟨_,_,_,_,ra,ta⟩ := a
  obtain ⟨_,_,_,_,rb,tb⟩ := b
  obtain ⟨_,_,_,_,rc,tc⟩ := c
  exact labels.triple h hq ra rb rc ta tb tc parts div

theorem PairLabels.local_factor (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    (large : lt C q ∈ theory M x) (reg : inRegAlg E e m A ∈ theory M x)
    (ia : integerRect A m m ∈ theory M x) (live : le one (weight A m) ∈ theory M x) :
    LabeledFactor M x q E e m T A (primeIndex q A m) (inst2 f (localRow q E m C A) y) :=
  ⟨_,_,_,_,labels.local_row h hq large reg ia live⟩

theorem PairLabels.identity_factor (labels : PairLabels M x E e m C f g y T)
    (q : PTm 1) (h : ReductionAt M x E e m C d) :
    LabeledFactor M x q E e m T (identityMat m) one (inst2 f (store m C one e) y) := by
  refine ⟨e,e,one,one,?_,(labels.stored_unit h).2⟩
  ipra_derive [field := h.field,base := h.base,ie := h.unit]
  exact unit_relation q field.andE₁.andE₁ base ie

theorem PairLabels.generator_factor (labels : PairLabels M x E e m C f g y T)
    (q : PTm 1) (h : ReductionAt M x E e m C d)
    (reg : inRegAlg E e m A ∈ theory M x) (ia : integerRect A m m ∈ theory M x)
    (live : le one (weight A m) ∈ theory M x) :
    LabeledFactor M x q E e m T A (weight A m) (inst2 f (store m C one e) y) := by
  refine ⟨e,algCoords A e m,one,one,?_,labels.generator_label h reg ia live⟩
  ipra_derive [base := h.base,ie := h.unit,reg,ia]
  exact generator_relation q base ie reg ia

#print axioms PairLabels.factor_product
#print axioms PairLabels.local_factor
#print axioms PairLabels.identity_factor
#print axioms PairLabels.generator_factor

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
