import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormActionAddress
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassIndex

/-! # From an embedding of fixed classes to a lower bound on the norm index -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G F : PTm 2} {J : PTm 3}
variable {k r h m n i j u v : PTm 1}

theorem ClassHom.index_of_embedding (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x)
    (pos : le one h ∈ theory M x) (ratio : le (n * h) m ∈ theory M x)
    (b : FixedClassEmbedding M x p q σ h m F J) :
    le n (orbitQuotient p q G r).card ∈ theory M x :=
  g.index_of_ratio s inv pos ratio (b.bound s g.target)

theorem PeriodicAction.norm_index {S : PTm 1} {ν : PTm 2}
    (t : PeriodicAction M x p S n) (g : RelativeNorm M x p q ν n)
    (inv : ActionInvariant M x p q S ν)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (d : ClassPresentations M x q.E q.e q.d q.D r)
    (pos : le one h ∈ theory M x) (ratio : le (n * h) m ∈ theory M x)
    (b : FixedClassEmbedding M x p q (normReader p p (actionReader S p.d) one k) h m F J) :
    le n (orbitQuotient p q (normReader p q ν n k) r).card ∈ theory M x :=
  (g.classHom c d).index_of_embedding (t.relativeNorm.classHom c c)
    (fun ha => t.norm_address g inv c ha) pos ratio b

#print axioms ClassHom.index_of_embedding
#print axioms PeriodicAction.norm_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
