import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicIndexBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtension

/-! # Lower bound for the explicit cyclic norm quotient -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G F : PTm 2} {J : PTm 3}
variable {k r h m n S P : PTm 1}

def cyclicClassAction (p : OrderProgram) (S k : PTm 1) :=
  normReader p.enlarged p.enlarged (actionReader (transportMatrix p p S) p.d) one k

def cyclicQuotient (p q : OrderProgram) (S P n k r : PTm 1) :=
  let ν := cyclicReader p q (transportMatrix p p S) P n
  orbitQuotient p.enlarged q.enlarged (normReader p.enlarged q.enlarged ν n k) r

theorem CyclicExtension.class_action (e : CyclicExtension M x p q S P n)
    (c : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k) :
    ClassHom M x p.enlarged p.enlarged k k (cyclicClassAction p S k) :=
  e.descent.periodic.relativeNorm.classHom c c

theorem CyclicExtension.index_bound (e : CyclicExtension M x p q S P n)
    (c : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (d : ClassPresentations M x q.enlarged.E q.enlarged.e q.d q.enlarged.D r)
    (pos : le one h ∈ theory M x) (ratio : le (n * h) m ∈ theory M x)
    (b : FixedClassEmbedding M x p.enlarged q.enlarged (cyclicClassAction p S k) h m F J) :
    le n (cyclicQuotient p q S P n k r).card ∈ theory M x :=
  e.descent.periodic.norm_index e.relativeNorm e.descent.action_invariant c d pos ratio b

#print axioms CyclicExtension.class_action
#print axioms CyclicExtension.index_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
