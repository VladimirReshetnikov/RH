import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealProductClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageKernel

/-! # Relative norm images of presented ideals and inclusion tests -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (columnsIn latticeMem)
open RationalMatrixAlgebra (identityMat matEq_refl matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algCoords_regRep)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2}
variable {n A J L m X Y : PTm 1}

theorem NormImage.of_presentation
    (g : NormImage M x p q ν (idealKernel p.E (identityMat p.d) p.d Y m) J)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : fullIdeal p.E A p.d ∈ theory M x)
    (h : IdealPresentation M x p.E p.e p.d A m m X Y)
    (mem : latticeMem A p.d (scaleMat (natCode m) p.e p.d one) ∈ theory M x) :
    NormImage M x p q ν A J := by
  have o := ipra_fact [ord] => order_ideal ord
  have prod := h.product ord o mem
  have unit : InIdeal M x (identityMat p.d) p.d p.e :=
    ⟨ipra_fact [ord] => ord.andE₂.andE₂.andE₁,ipra_fact [ord] => (order_unit ord).andE₁⟩
  refine ⟨a,g.full,?_,?_⟩
  · intro Z z
    exact g.image ((prod.mul z unit).congr ord prod.full z.integral
      (ipra_fact [ord] => algCoords_regRep p.E p.e p.d Z ord.andE₁.andE₁.andE₁))
  intro L t s l it is' test Z z
  refine g.transfer l it is' ?_ z
  intro U u
  exact test ((prod.swap ord).into ord a (fun v w => w.left ord a v.integral) u)

theorem RelativeNorm.presentation_image (h : RelativeNorm M x p q ν n)
    (a : fullIdeal p.E A p.d ∈ theory M x)
    (pres : IdealPresentation M x p.E p.e p.d A m m X Y)
    (mem : latticeMem A p.d (scaleMat (natCode m) p.e p.d one) ∈ theory M x) :
    NormImage M x p q ν A
      (idealKernel q.E (identityMat q.d) q.d (inst2 ν Y (var 0)) (pw m n)) :=
  (h.order.kernel h pres mem).of_presentation h.source a pres mem

theorem NormImage.member (g : NormImage M x p q ν A J)
    (ord : orderData q.E q.e q.d q.D ∈ theory M x)
    (l : fullIdeal q.E L q.d ∈ theory M x)
    (test : ∀ {V}, InIdeal M x A p.d V → latticeMem L q.d (inst2 ν V (var 0)) ∈ theory M x)
    {Z : PTm 1} (z : InIdeal M x J q.d Z) : InIdeal M x L q.d Z := by
  have ie := ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  have f : ScalesInto M x q L q.e q.e Z := by
    refine g.transfer l ie ie ?_ z
    intro V v
    refine ⟨_,⟨(g.image v).integral,test v⟩,?_⟩
    ipra_derive []
    exact matEq_refl _ _ _
  obtain ⟨U,u,eq⟩ := f
  refine u.congr ord l z.integral ?_
  ipra_derive [ord,eq]
  apply matEq_symm
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [eq]
  linear_combination eq

theorem NormImage.columns (g : NormImage M x p q ν A J)
    (ord : orderData q.E q.e q.d q.D ∈ theory M x)
    (l : fullIdeal q.E L q.d ∈ theory M x)
    (test : ∀ {V}, InIdeal M x A p.d V → latticeMem L q.d (inst2 ν V (var 0)) ∈ theory M x) :
    columnsIn L J q.d q.d ∈ theory M x :=
  columns_of_members ord g.full (fun z => g.member ord l test z)

#print axioms NormImage.of_presentation
#print axioms RelativeNorm.presentation_image
#print axioms NormImage.member
#print axioms NormImage.columns

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
