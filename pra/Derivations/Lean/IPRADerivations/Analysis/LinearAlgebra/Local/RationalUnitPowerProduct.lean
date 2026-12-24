import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Size identities for powers acting on a unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

def powerTimes {n : ℕ} (E e d v w k : PTm n) := algMul E d (powerValue E e d v k) w

ipra_subst powerTimes [subst_algMul,subst_powerValue]

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w : PTm 1}

theorem UnitColumn.pow_mul (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (i : PTm 1) :
    UnitColumn M x p (powerTimes p.E p.e p.d v w i) :=
  (a.power ord i).mul b ord

theorem UnitColumn.pow_mul_zero (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    (unitSize p.d p.D (powerTimes p.E p.e p.d v w zero) ≐ unitSize p.d p.D w) ∈ theory M x := by
  refine (a.pow_mul b ord zero).size_congr b ?_
  unfold powerTimes
  ipra_derive [ord]
  have z := powerValue_zero (Γ := [orderData p.E p.e p.d p.D]) p.E p.e p.d v
  ipra_alg_expr ord.andE₁.andE₁ with [z]
  rw [z,_root_.one_mul]

theorem UnitColumn.pow_mul_succ (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (i : PTm 1) :
    (unitSize p.d p.D (powerTimes p.E p.e p.d v w (succ i)) ≐
      unitSize p.d p.D (algMul p.E p.d v (powerTimes p.E p.e p.d v w i))) ∈ theory M x := by
  refine (a.pow_mul b ord (succ i)).size_congr (a.mul (a.pow_mul b ord i) ord) ?_
  unfold powerTimes
  ipra_derive [ord]
  have s := powerValue_succ (Γ := [orderData p.E p.e p.d p.D]) p.E p.e p.d v i
  ipra_alg_expr ord.andE₁.andE₁ with [s]
  rw [s,_root_.mul_assoc]

theorem UnitColumn.pow_mul_cancel (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (i : PTm 1) :
    (unitSize p.d p.D (algMul p.E p.d (powerTimes p.E p.e p.d v w i)
      (unitInverse p.E p.e p.d w)) ≐
      unitSize p.d p.D (powerValue p.E p.e p.d v i)) ∈ theory M x := by
  refine ((a.pow_mul b ord i).mul (b.inverse ord).1 ord).size_congr (a.power ord i) ?_
  ipra_derive [ord,iw := b.integral,nw := b.unit]
  have inv := inverse_of_norm ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iw nw
  exact associate_cancel ord.andE₁.andE₁.andE₁ (powerValue p.E p.e p.d v i) inv

#print axioms subst_powerTimes
#print axioms UnitColumn.pow_mul
#print axioms UnitColumn.pow_mul_zero
#print axioms UnitColumn.pow_mul_succ
#print axioms UnitColumn.pow_mul_cancel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
