import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyByMembers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage

/-! # Ideal class equality via a homothety on members

A common multiplier u and positive denominator r give the same equation
uZ = rZ' in both directions. Class equality supplies such a multiplier
with r equal to the weight of the source ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

structure MemberHomothety (M : PRAModel) (x : M.V) (E d A B u r : PTm 1) : Prop where
  integral : integerRect u d one ∈ theory M x
  live : neg (vecZero u d) ∈ theory M x
  positive : le one r ∈ theory M x
  forward : ∀ {Z}, InIdeal M x B d Z → ∃ Z', InIdeal M x A d Z' ∧
    matEq (algMul E d u Z) (scaleMat (natCode r) Z' d one) d one ∈ theory M x
  back : ∀ {Z'}, InIdeal M x A d Z' → ∃ Z, InIdeal M x B d Z ∧
    matEq (algMul E d u Z) (scaleMat (natCode r) Z' d one) d one ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D A B u r : PTm 1}

theorem member_homothety (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (b : fullIdeal E B d ∈ theory M x)
    (eq : (classIndex E e d D A ≐ classIndex E e d D B) ∈ theory M x) :
    MemberHomothety M x E d A B (multiplier E e d D A B) (weight B d) := by
  have hit := ipra_fact [ord,a,b,eq] => equivalent_of_classIndex ord a b eq
  have data := ipra_fact [ord,a,b,hit] => homothetyBit_spec ord.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₂ a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit
  obtain ⟨iu,t⟩ := mem_and_iff.mp data
  obtain ⟨lu,t⟩ := mem_and_iff.mp t
  have span := (mem_and_iff.mp t).2
  refine ⟨iu,lu,ipra_fact [b] => b.andE₂.andE₁,?_,?_⟩
  · intro Z z
    have h := ipra_fact [ord,a,b,iz := z.integral,mz := z.member,span] =>
      move_member (b := weight B d) ord a b iz mz span
    obtain ⟨iw,t⟩ := mem_and_iff.mp h
    obtain ⟨mw,eq⟩ := mem_and_iff.mp t
    exact ⟨_,⟨iw,mw⟩,eq⟩
  · intro Z z
    have h := ipra_fact [ord,a,b,iz := z.integral,mz := z.member,span] =>
      preimage_member (b := weight B d) ord a b iz mz span
    obtain ⟨iw,t⟩ := mem_and_iff.mp h
    obtain ⟨mw,eq⟩ := mem_and_iff.mp t
    exact ⟨_,⟨iw,mw⟩,eq⟩

theorem MemberHomothety.class_eq (f : MemberHomothety M x E d A B u r)
    (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (b : fullIdeal E B d ∈ theory M x) :
    (classIndex E e d D A ≐ classIndex E e d D B) ∈ theory M x :=
  class_of_member_maps ord a b f.integral f.live f.positive f.forward f.back

#print axioms member_homothety
#print axioms MemberHomothety.class_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
