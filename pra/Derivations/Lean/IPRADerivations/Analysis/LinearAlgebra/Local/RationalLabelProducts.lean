import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabelCompanion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormRelation

/-! # Reading a principal triple of labeled columns

With three norm relations, the distinguished factors account for the
whole prime power. Only the individual columns need labels. Applying
the principal rule to three copies of the unit also fixes its label
under the diagonal operation. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalIntegralRepresentation (normRelation normRelation_mul normRelation_principal
  quotientColumn norm_unit)
open RationalLocalInversion (scaleMat_one)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra (matMul matEq matEq_refl matEq_symm matEq_trans matMul_congr_left
  matMul_id_left)
open RationalStarAlgebraTraceForm (algMul isRatAlg_leftUnit)

variable {M : PRAModel} {x : M.V} {E e m C d y : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.triple (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d)
    {q A B D X₁ X₂ X₃ Y₁ Y₂ Y₃ t₁ t₂ t₃ h₁ h₂ h₃ u₁ u₂ u₃ i j k : PTm 1}
    (hq : prime q ∈ theory M x)
    (a : normRelation q E e m A X₁ Y₁ t₁ h₁ u₁ ∈ theory M x)
    (b : normRelation q E e m B X₂ Y₂ t₂ h₂ u₂ ∈ theory M x)
    (c : normRelation q E e m D X₃ Y₃ t₃ h₃ u₃ ∈ theory M x)
    (ta : T h₁ Y₁ i) (tb : T h₂ Y₂ j) (tc : T h₃ Y₃ k)
    (parts : (t₁*t₂*t₃ ≐ pw q m) ∈ theory M x)
    (div : peDivRect q one (matMul (matMul A B m m m) D m m m) m m ∈ theory M x) :
    (k ≐ inst3 g i j y) ∈ theory M x := by
  let β := algMul E m Y₁ Y₂
  refine labels.principal (t := h₁*h₂) (β := β)
    (W := quotientColumn q (algMul E m β Y₃) m) (u := q) ta tb tc ?_ ?_ ?_
  · ipra_derive []
    exact .eqRefl _
  · ipra_derive []
    exact matEq_refl _ _ _
  · ipra_derive [hq,field := h.field,base := h.base,a,b,c,parts,div]
    have pair := normRelation_mul field.andE₁ base a b
    exact normRelation_principal hq field.andE₁ base pair c parts div

theorem PairLabels.unit_diagonal (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) {o : PTm 1} (tag : T one e o) :
    (inst3 g o o y ≐ o) ∈ theory M x := by
  have mul : matEq (algMul E m e e) e m one ∈ theory M x := by
    ipra_derive [field := h.field]
    exact matEq_trans (matMul_congr_left e m m one (isRatAlg_leftUnit field.andE₁.andE₁))
      (matMul_id_left e m one)
  have idx : (one * one ≐ (one : PTm 1)) ∈ theory M x := by
    ipra_derive []
    exact one_mul _
  have rel : principalRelation E m e one e one e one ∈ theory M x := by
    ipra_derive [field := h.field,base := h.base,ie := h.unit,mul]
    have val := (norm_unit field.andE₁.andE₁ base ie).eqTrans (one_mul one).eqSymm
    unfold principalRelation
    exact ipra_and [ie,val,le_refl one,Gcd.coprime_symm (coprime_one (one*one)),
      matEq_trans mul (matEq_symm (scaleMat_one _ _ _))]
  have eq := labels.principal (t := one) (β := e) (W := e) (u := one) tag tag tag idx mul rel
  ipra_derive [eq]
  exact eq.eqSymm

theorem PairLabels.stored_unit_diagonal (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) :
    let o := inst2 f (store m C one e) y
    (inst3 g o o y ≐ o) ∈ theory M x :=
  labels.unit_diagonal h (labels.stored_unit h).2

#print axioms PairLabels.triple
#print axioms PairLabels.unit_diagonal
#print axioms PairLabels.stored_unit_diagonal

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
