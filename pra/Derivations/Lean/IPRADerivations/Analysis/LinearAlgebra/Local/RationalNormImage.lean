import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest

/-! # Images of ideals under a relative norm via two multipliers -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)
open RationalMatrixAlgebra (identityMat)

/-- A test tZ ∈ sL on the target order. -/
def ScalesInto (M : PRAModel) (x : M.V) (q : OrderProgram) (L t s Z : PTm 1) : Prop :=
  ∃ W, InIdeal M x L q.d W ∧
    matEq (algMul q.E q.d t Z) (algMul q.E q.d s W) q.d one ∈ theory M x

/-- The image contains the norms of the members and inherits every
test tZ ∈ sL that holds on these norms. -/
structure NormImage (M : PRAModel) (x : M.V) (p q : OrderProgram) (ν : PTm 2) (B J : PTm 1) : Prop where
  source : fullIdeal p.E B p.d ∈ theory M x
  full : fullIdeal q.E J q.d ∈ theory M x
  image : ∀ {Z}, InIdeal M x B p.d Z → InIdeal M x J q.d (inst2 ν Z (var 0))
  transfer : ∀ {L t s}, fullIdeal q.E L q.d ∈ theory M x →
    integerRect t q.d one ∈ theory M x → integerRect s q.d one ∈ theory M x →
    (∀ {Z}, InIdeal M x B p.d Z → ScalesInto M x q L t s (inst2 ν Z (var 0))) →
    ∀ {Y}, InIdeal M x J q.d Y → ScalesInto M x q L t s Y

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1}

theorem RelativeNorm.order (h : RelativeNorm M x p q ν n) :
    NormImage M x p q ν (identityMat p.d) (identityMat q.d) := by
  have a := h.source
  have b := h.target
  refine ⟨ipra_fact [a] => order_ideal a,ipra_fact [b] => order_ideal b,?_,?_⟩
  · intro Z z
    have iz := h.integral z.integral
    exact ⟨iz,ipra_fact [b,iz] => order_member b iz⟩
  intro L t s l _ _ test Y y
  have unit : InIdeal M x (identityMat p.d) p.d p.e :=
    ⟨ipra_fact [a] => a.andE₂.andE₂.andE₁,ipra_fact [a] => (order_unit a).andE₁⟩
  obtain ⟨W,w,eq⟩ := test unit
  refine ⟨_,w.left b l y.integral,?_⟩
  ipra_derive [b,eq,u := h.unit]
  have c := b.andE₁.andE₁
  ipra_alg_expr c with [eq,u]
  linear_combination RationalAlgebraQuotient.view c Y * eq -
    RationalAlgebraQuotient.view c Y * RationalAlgebraQuotient.view c t * u

#print axioms RelativeNorm.order

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
