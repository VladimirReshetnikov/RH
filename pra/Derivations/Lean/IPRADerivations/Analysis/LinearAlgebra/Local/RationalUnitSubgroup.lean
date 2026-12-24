import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelChange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Cosets of a subgroup of integral units -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

structure UnitSubgroup (M : PRAModel) (x : M.V) (p : OrderProgram) (U : PTm 1 → Prop) : Prop where
  one_mem : U p.e
  congr : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
    matEq v w p.d one ∈ theory M x → U v → U w
  mul : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
    U v → U w → U (algMul p.E p.d v w)
  inv : ∀ {v}, UnitColumn M x p v → U v → U (unitInverse p.E p.e p.d v)

def UnitCoset (M : PRAModel) (x : M.V) (p : OrderProgram) (U : PTm 1 → Prop)
    (v w : PTm 1) : Prop :=
  ∃ u, UnitColumn M x p u ∧ U u ∧ matEq (algMul p.E p.d u v) w p.d one ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {U : PTm 1 → Prop} {S n v w : PTm 1}

theorem UnitSubgroup.coset_iff (h : UnitSubgroup M x p U)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w) :
    UnitCoset M x p U v w ↔ U (unitRatio p v w) := by
  obtain ⟨r,eq⟩ := a.ratio b ord
  constructor
  · rintro ⟨u,c,hu,link⟩
    refine h.congr c r ?_ hu
    ipra_derive [inv := (a.inverse ord).2,ord,link]
    unfold unitRatio
    ipra_alg_expr ord.andE₁.andE₁ with [link,inv]
    rw [← link,_root_.mul_assoc,inv,_root_.mul_one]
  · exact fun hr => ⟨_,r,hr,eq⟩

theorem UnitSubgroup.coset_one (h : UnitSubgroup M x p U) (t : PeriodicAction M x p S n)
    (a : UnitColumn M x p v) : UnitCoset M x p U p.e v ↔ U v := by
  constructor
  · rintro ⟨u,b,hu,eq⟩
    refine h.congr b a ?_ hu
    ipra_derive [ord := t.source,eq]
    ipra_alg_expr ord.andE₁.andE₁ with [eq]
    simpa only [_root_.mul_one] using eq
  · intro hv
    refine ⟨v,a,hv,?_⟩
    ipra_derive [ord := t.source]
    ipra_alg_expr ord.andE₁.andE₁

#print axioms UnitSubgroup.coset_iff
#print axioms UnitSubgroup.coset_one

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
