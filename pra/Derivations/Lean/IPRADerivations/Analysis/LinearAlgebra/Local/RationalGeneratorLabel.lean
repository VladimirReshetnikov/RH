import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabelCompanion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormGenerators

/-! # Labels at index one

At index one, every integral column of positive norm differs from
the unit by an allowed shift. This applies to the coordinates of
an integral regular matrix of positive weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good good_one good_of_split subst_good)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_comm)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_add integer_neg integer_mul)
open RationalIntegralRepresentation (norm norm_unit norm_coordinates)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_one)
open RationalMatrixAlgebra (matEq subst_matEq matEq_refl matEq_symm matEq_trans)
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algCoords inRegAlg)

variable {M : PRAModel} {x : M.V} {E e m C d X J y : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.unit_label (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (ix : integerRect X m one ∈ theory M x)
    (live : le one (norm E m X) ∈ theory M x) :
    T one X (inst2 f (store m C one e) y) := by
  have same : ((one : PTm 1) ≐ one) ∈ theory M x := by ipra_derive []; exact .eqRefl _
  have ok : good one (norm E m e) ∈ theory M x := by
    ipra_derive [field := h.field,base := h.base,ie := h.unit]
    ipra_rw [norm_unit field.andE₁.andE₁ base ie] using [subst_good]
    exact good_one
  have target : good one (norm E m X) ∈ theory M x := by
    ipra_derive [live]
    exact good_of_split (le_refl one) live (one_mul _).eqSymm (Gcd.coprime_symm (coprime_one _))
  let D := matSub X e m one
  have shift : (integerRect D m one ⋏
      matEq X (matAdd e (scaleMat (natCode (one*one)) D m one) m one) m one) ∈ theory M x := by
    ipra_derive [ix,ie := h.unit]
    refine .andI (integer_add ix (integer_neg ie)) ?_
    ipra_rw [one_mul one] using [subst_matEq,subst_matAdd,subst_scaleMat,subst_natCode]
    exact matEq_symm (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_one _ _ _))
      (matEq_trans (matAdd_comm _ _ _ _) (matAdd_sub_cancel _ _ _ _)))
  exact (labels.transport (D := D) (i := inst2 f (store m C one e) y) same h.unit ok ix target
    shift.1 shift.2).mp (labels.stored_unit h).2

theorem PairLabels.generator_label (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (reg : inRegAlg E e m J ∈ theory M x)
    (ij : integerRect J m m ∈ theory M x) (live : le one (weight J m) ∈ theory M x) :
    T one (algCoords J e m) (inst2 f (store m C one e) y) := by
  refine labels.unit_label h ?_ ?_
  · ipra_derive [ij,ie := h.unit]
    exact integer_mul ij ie
  · ipra_derive [base := h.base,ie := h.unit,reg,ij,live]
    exact le_congr (.eqRefl one) (norm_coordinates base ie reg ij).eqSymm live

#print axioms PairLabels.unit_label
#print axioms PairLabels.generator_label

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
