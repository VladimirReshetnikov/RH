import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNormComparison
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Cancellation of a common multiplier in a norm tag -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_right)

/-- Compare values of a multiplicative character using only equality of its codes.
All laws are restricted to arguments prime to r. -/
structure NormTag (M : PRAModel) (x : M.V) (E d r : PTm 1) (F : PTm 2) : Prop where
  principal : ∀ {u}, (gcd r u ≐ one) ∈ theory M x → ElementNorm M x E d u →
    (inst2 F u (var 0) ≐ inst2 F one (var 0)) ∈ theory M x
  mul_iff : ∀ {u v w}, (gcd r u ≐ one) ∈ theory M x → (gcd r v ≐ one) ∈ theory M x →
    (gcd r w ≐ one) ∈ theory M x →
    ((inst2 F (u*w) (var 0) ≐ inst2 F (v*w) (var 0)) ∈ theory M x ↔
      (inst2 F u (var 0) ≐ inst2 F v (var 0)) ∈ theory M x)

variable {M : PRAModel} {x : M.V} {E e d D k r i j : PTm 1} {F : PTm 2} {u v w : PTm 1}

theorem NormTag.compare (t : NormTag M x E d r F)
    (hu : (gcd r u ≐ one) ∈ theory M x) (hv : (gcd r v ≐ one) ∈ theory M x)
    (hw : (gcd r w ≐ one) ∈ theory M x) (a : ElementNorm M x E d (u*w))
    (b : ElementNorm M x E d (v*w)) :
    (inst2 F u (var 0) ≐ inst2 F v (var 0)) ∈ theory M x := by
  have f := t.principal (ipra_fact [hu,hw] => coprime_mul_right hu hw) a
  have g := t.principal (ipra_fact [hv,hw] => coprime_mul_right hv hw) b
  exact (t.mul_iff hu hv hw).mp (ipra_fact [f,g] => f.eqTrans g.eqSymm)

theorem NormTag.product (t : NormTag M x E d r F) (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hr : dvd r k ∈ theory M x)
    (hi : (classBit E e d D i ≐ one) ∈ theory M x) (hj : (classBit E e d D j ≐ one) ∈ theory M x) :
    (inst2 F (classCofactor E e d D k (classTimes E e d D k i j)) (var 0) ≐
      inst2 F (classCofactor E e d D k i * classCofactor E e d D k j) (var 0)) ∈ theory M x := by
  obtain ⟨ci,si⟩ := h.coprime ord hi hr
  obtain ⟨cj,sj⟩ := h.coprime ord hj hr
  exact t.compare (h.coprime ord (h.active ord hi hj) hr).1
    (ipra_fact [ci,cj] => coprime_mul_right ci cj) (ipra_fact [si,sj] => coprime_mul_right si sj)
    (h.norm_product_size ord hi hj) (h.norm_factors ord hi hj)

#print axioms NormTag.compare
#print axioms NormTag.product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
