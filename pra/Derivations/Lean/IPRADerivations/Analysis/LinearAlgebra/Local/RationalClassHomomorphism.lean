import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNormCongruence

/-! # A computed homomorphism of ideal class groups -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1} {G : PTm 2} {a b u v : PTm 1}

abbrev OrderProgram.Active (p : OrderProgram) (M : PRAModel) (x : M.V) (a : PTm 1) :=
  (classBit p.E p.e p.d p.D a ≐ one) ∈ theory M x

abbrev OrderProgram.times (p : OrderProgram) (k i j : PTm 1) :=
  classTimes p.E p.e p.d p.D k i j

abbrev OrderProgram.principal (p : OrderProgram) :=
  classIndex p.E p.e p.d p.D (identityMat p.d)

structure ClassHom (M : PRAModel) (x : M.V) (p q : OrderProgram) (k r : PTm 1) (G : PTm 2) : Prop where
  source : orderData p.E p.e p.d p.D ∈ theory M x
  target : orderData q.E q.e q.d q.D ∈ theory M x
  dom : ClassPresentations M x p.E p.e p.d p.D k
  cod : ClassPresentations M x q.E q.e q.d q.D r
  active : ∀ {i}, p.Active M x i → q.Active M x (inst2 G i (var 0))
  unit : (inst2 G p.principal (var 0) ≐ q.principal) ∈ theory M x
  mul : ∀ {i j}, p.Active M x i → p.Active M x j →
    (inst2 G (p.times k i j) (var 0) ≐ q.times r (inst2 G i (var 0)) (inst2 G j (var 0))) ∈ theory M x

theorem RelativeNorm.classHom (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) (d : ClassPresentations M x q.E q.e q.d q.D r) :
    ClassHom M x p q k r (normReader p q ν n k) := by
  refine ⟨h.source,h.target,c,d,?_,?_,?_⟩
  · intro i hi
    rw [normReader_at]
    exact h.active c hi
  · rw [normReader_at]
    exact h.principal c
  · intro i j hi hj
    rw [normReader_at,normReader_at,normReader_at]
    exact h.multiplicative c d hi hj

theorem OrderProgram.times_congr (p : OrderProgram) (k : PTm 1)
    (l : (a ≐ b) ∈ theory M x) (s : (u ≐ v) ∈ theory M x) :
    (p.times k a u ≐ p.times k b v) ∈ theory M x := by
  unfold times
  ipra_derive [l,s]
  ipra_rw [l,s] using [subst_classTimes]

theorem ClassHom.translate (f : ClassHom M x p q k r G) (ha : q.Active M x a)
    (hi : p.Active M x i) (hj : p.Active M x j) :
    (q.times r (q.times r a (inst2 G i (var 0))) (inst2 G j (var 0)) ≐
      q.times r a (inst2 G (p.times k i j) (var 0))) ∈ theory M x := by
  have h := f.cod.assoc f.target ha (f.active hi) (f.active hj)
  have e := q.times_congr r (a := a) (b := a) (by ipra_derive []; exact .eqRefl _) (f.mul hi hj)
  exact ipra_fact [h,e] => h.eqTrans e.eqSymm

#print axioms RelativeNorm.classHom
#print axioms OrderProgram.times_congr
#print axioms ClassHom.translate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
