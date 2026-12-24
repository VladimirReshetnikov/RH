import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClosure
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Binary products of full ideals with two-term decompositions -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockTriangular (matAdd)
open RationalCosetCode (latticeMem_congr)
open RationalIntegralBlocks (integer_add)
open RationalMatrixAlgebra (matEq)

structure InIdeal (M : PRAModel) (x : M.V) (A d X : PTm 1) : Prop where
  integral : integerRect X d one ∈ theory M x
  member : latticeMem A d X ∈ theory M x

/-- A product with an explicit bound on the number of summands.
Two summands suffice when one ideal has a presentation. -/
structure IdealProduct (M : PRAModel) (x : M.V) (E d A B C : PTm 1) : Prop where
  full : fullIdeal E C d ∈ theory M x
  mul : ∀ {X Y}, InIdeal M x A d X → InIdeal M x B d Y → InIdeal M x C d (algMul E d X Y)
  decompose : ∀ {Z}, InIdeal M x C d Z →
    ∃ X Y U V, InIdeal M x A d X ∧ InIdeal M x B d Y ∧ InIdeal M x A d U ∧ InIdeal M x B d V ∧
      matEq (matAdd (algMul E d X Y) (algMul E d U V) d one) Z d one ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D A B C X Y : PTm 1}

theorem InIdeal.congr (h : InIdeal M x A d X) (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (iy : integerRect Y d one ∈ theory M x)
    (eq : matEq X Y d one ∈ theory M x) : InIdeal M x A d Y := by
  refine ⟨iy,?_⟩
  ipra_derive [ord,a,ix := h.integral,mx := h.member,iy,eq]
  exact latticeMem_congr a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ix iy eq mx

theorem InIdeal.add (h : InIdeal M x A d X) (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (g : InIdeal M x A d Y) :
    InIdeal M x A d (matAdd X Y d one) := by
  refine ⟨ipra_fact [ix := h.integral,iy := g.integral] => integer_add ix iy,?_⟩
  ipra_derive [ord,a,ix := h.integral,mx := h.member,iy := g.integral,my := g.member]
  exact ideal_add a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ix mx iy my

theorem InIdeal.left (h : InIdeal M x A d X) (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (iy : integerRect Y d one ∈ theory M x) :
    InIdeal M x A d (algMul E d Y X) :=
  ⟨ipra_fact [ord,iy,ix := h.integral] => integer_product ord.andE₂.andE₁ iy ix,
   ipra_fact [ord,a,iy,ix := h.integral,mx := h.member] => ideal_left ord a iy ix mx⟩

#print axioms InIdeal.congr
#print axioms InIdeal.add
#print axioms InIdeal.left

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
