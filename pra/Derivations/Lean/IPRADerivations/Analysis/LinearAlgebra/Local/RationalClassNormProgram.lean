import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws

/-! # Computing the class norm from a single presentation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat subst_identityMat)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}

def normBasis (p : OrderProgram) (k i : PTm 1) :=
  presentationY p.E p.e p.d (classBasis p.d p.D i) k

def normIdeal (p q : OrderProgram) (ν : PTm 2) (n k i : PTm 1) :=
  idealKernel q.E (identityMat q.d) q.d (inst2 ν (normBasis p k i) (var 0)) (pw k n)

def normAddress (p q : OrderProgram) (ν : PTm 2) (n k i : PTm 1) :=
  classIndex q.E q.e q.d q.D (normIdeal p q ν n k i)

/-- A single binary term, with the class address in slot zero and the
original parameters in slot one. -/
def normReader (p q : OrderProgram) (ν : PTm 2) (n k : PTm 1) : PTm 2 :=
  let up (x : PTm 1) := inst1 x (var 1)
  let Y := presentationY (up p.E) (up p.e) (up p.d) (classBasis (up p.d) (up p.D) (var 0)) (up k)
  classIndex (up q.E) (up q.e) (up q.d) (up q.D)
    (idealKernel (up q.E) (identityMat (up q.d)) (up q.d) (inst2 ν Y (var 1)) (pw (up k) (up n)))

theorem normReader_at (p q : OrderProgram) (ν : PTm 2) (n k i : PTm 1) :
    inst2 (normReader p q ν n k) i (var 0) = normAddress p q ν n k i := by
  change Syn.subst ![i,var 0] (normReader p q ν n k) = _
  simp only [normReader,normAddress,normIdeal,normBasis,subst_classIndex,subst_idealKernel,
    subst_identityMat,subst_inst2,subst_presentationY,subst_classBasis,subst_inst1,subst_ap2,pw,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem RelativeNorm.canonical (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) (hi : (classBit p.E p.e p.d p.D i ≐ one) ∈ theory M x) :
    let A := idealKernel p.E (identityMat p.d) p.d (normBasis p k i) k
    NormImage M x p q ν A (normIdeal p q ν n k i) ∧
      (classIndex p.E p.e p.d p.D A ≐ i) ∈ theory M x := by
  have ord := h.source
  have a := ipra_fact [ord,hi] => (class_entry ord hi).andE₂.andE₁
  have u := (c.read hi).product ord h.order.source (c.modulus.contains hi)
  exact ⟨h.order.kernel h (c.read hi) (c.modulus.contains hi),
    ipra_fact [hi,e := u.unit ord a] => e.eqTrans (classBit_spec hi).andE₂⟩

theorem NormImage.address (g : NormImage M x p q ν B J) (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) (hi : (classBit p.E p.e p.d p.D i ≐ one) ∈ theory M x)
    (eq : (classIndex p.E p.e p.d p.D B ≐ i) ∈ theory M x) :
    (normAddress p q ν n k i ≐ classIndex q.E q.e q.d q.D J) ∈ theory M x := by
  obtain ⟨f,e⟩ := h.canonical c hi
  exact f.class_eq g h (ipra_fact [e,eq] => e.eqTrans eq.eqSymm)

#print axioms normReader_at
#print axioms RelativeNorm.canonical
#print axioms NormImage.address

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
