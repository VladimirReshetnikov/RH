import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNormAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagCongruence

/-! # Multiplicativity and congruence of the class norm -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}
open private address_congr from IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws

/-- No presentation in the target order is needed for this congruence. -/
theorem RelativeNorm.congruence (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) :
    ClassImage.TagCongruence M x p.E p.e p.d p.D k (normReader p q ν n k) := by
  intro i u v hi hu hv eq
  rw [normReader_at,normReader_at] at eq ⊢
  ipra_derive [eq,f := h.action c hi hu,g := h.action c hi hv]
  exact ipra_chain [f,address_congr q.E q.e q.d q.D
    (inst2 ν (normBasis p k i) (var 0)) (pw k n) eq,← g]

private theorem times_left {s : ℕ} {Γ : List (Fm PTm s)}
    (E e d D r j : PTm s) {a b : PTm s} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] classTimes E e d D r a j ≐ classTimes E e d D r b j := by
  ipra_rw [eq] using [subst_classTimes]

theorem RelativeNorm.multiplicative (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) (d : ClassPresentations M x q.E q.e q.d q.D r)
    (hi : (classBit p.E p.e p.d p.D i ≐ one) ∈ theory M x)
    (hj : (classBit p.E p.e p.d p.D j ≐ one) ∈ theory M x) :
    (normAddress p q ν n k (classTimes p.E p.e p.d p.D k i j) ≐
      classTimes q.E q.e q.d q.D r (normAddress p q ν n k i) (normAddress p q ν n k j)) ∈ theory M x := by
  have ord := h.target
  have o := h.order.full
  have ho := ipra_fact [ord,o] => (class_list ord o).andE₂.andE₁
  have ht := h.active c hj
  have it := h.integral (c.read hi).integral.2
  have hm := ipra_fact [hk := c.modulus.positive] => pw_one_le hk n
  have prod := d.shift ord ho ht it hm
  have unit := ipra_fact [f := d.comm ord ho ht,g := d.unit ord ht] => f.eqTrans g
  have e := ipra_fact [ord,o,it,hm] => kernel_on_class ord o it hm
  ipra_derive [act := h.action c hi hj,prod,unit,e]
  exact ipra_chain [act,← address_congr q.E q.e q.d q.D
    (inst2 ν (normBasis p k i) (var 0)) (pw k n) unit,← prod,
    times_left q.E q.e q.d q.D r (normAddress p q ν n k j) e]

#print axioms RelativeNorm.congruence
#print axioms RelativeNorm.multiplicative

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
