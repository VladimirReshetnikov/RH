import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSubgroup
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedIdentityUnit

/-! # Multiplicative congruence and stability of unit cosets -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalMatrixAlgebra (matMul matEq_trans matEq_symm matMul_congr_right)
open RationalCyclicProduct (respects_at)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1} {U : PTm 1 → Prop}

theorem UnitSubgroup.congruence (h : UnitSubgroup M x p U) (t : PeriodicAction M x p S n) :
    UnitCongruence M x p (UnitCoset M x p U) := by
  constructor
  · intro v w _ _ eq
    refine ⟨p.e,t.identity_fixed.column,h.one_mem,?_⟩
    ipra_derive [ord := t.source,eq]
    ipra_alg_expr ord.andE₁.andE₁ with [eq]
    simpa only [_root_.one_mul] using eq
  · rintro v w _ _ ⟨u,a,hu,e⟩
    obtain ⟨b,inv⟩ := a.inverse t.source
    refine ⟨_,b,h.inv a hu,?_⟩
    ipra_derive [ord := t.source,e,inv]
    ipra_alg_expr ord.andE₁.andE₁ with [e,inv]
    rw [← e,_root_.mul_left_comm,← _root_.mul_assoc,inv,_root_.one_mul]
  · rintro v w z _ _ _ ⟨u,a,hu,e⟩ ⟨r,b,hr,f⟩
    refine ⟨_,b.mul a t.source,h.mul b a hr hu,?_⟩
    ipra_derive [ord := t.source,e,f]
    ipra_alg_expr ord.andE₁.andE₁ with [e,f]
    rw [_root_.mul_assoc,e,f]
  · rintro v v' w w' _ _ _ _ ⟨u,a,hu,e⟩ ⟨r,b,hr,f⟩
    refine ⟨_,a.mul b t.source,h.mul a b hu hr,?_⟩
    ipra_derive [ord := t.source,e,f]
    ipra_alg_expr ord.andE₁.andE₁ with [e,f]
    rw [← e,← f]
    ring

theorem stable_cosets (t : PeriodicAction M x p S n)
    (s : ∀ {v}, UnitColumn M x p v → U v → U (matMul S v p.d p.d one)) :
    StableCongruence M x p S (UnitCoset M x p U) := by
  rintro v w _ _ ⟨u,a,hu,e⟩
  refine ⟨_,a.action t,s a hu,?_⟩
  ipra_derive [ord := t.source,act := t.action,e]
  exact matEq_trans (matEq_symm (respects_at ord.andE₁.andE₁ act u v))
    (matMul_congr_right S p.d p.d one e)

#print axioms UnitSubgroup.congruence
#print axioms stable_cosets

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
