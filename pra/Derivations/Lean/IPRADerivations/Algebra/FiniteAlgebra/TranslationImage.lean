import IPRADerivations.Algebra.FiniteAlgebra.TranslationCover
import IPRADerivations.Algebra.FiniteAlgebra.TranslationRepresentatives

/-! # The image of an endomorphism gives a subgroup and a coset cover -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G : PTm 2}

theorem Hom.identity (f : Hom M x p F) (l : Group M x p) :
    (read F p.e ≐ p.e) ∈ theory M x := by
  have h := f.into l.identity
  refine l.cancel_left h l.identity h ?_
  ipra_derive [m := f.map l.identity l.identity,e := l.right l.identity,r := l.right h]
  exact m.eqSymm.eqTrans ((congrInst2 F e (.eqRefl (var 0))).eqTrans r.eqSymm)

theorem Hom.image (f : Hom M x p F) (l : Group M x p) : Subgroup M x p F p.size := by
  refine ⟨f.into,⟨p.e,l.identity,f.identity l⟩,?_,?_⟩
  · intro i j hi hj
    exact ⟨p.mul i j,l.closed hi hj,f.map hi hj⟩
  · intro i hi
    obtain ⟨j,hj,e⟩ := l.divide hi l.identity
    refine ⟨j,hj,?_⟩
    ipra_derive [m := f.map hi hj,e,u := f.identity l]
    exact m.eqSymm.eqTrans ((congrInst2 F e (.eqRefl (var 0))).eqTrans u)

theorem Hom.covering (f : Hom M x p G) (l : Group M x p) (F : PTm 2) :
    Covering M x p F G (p.cosetRows F G p.size) (p.cosetCount F G p.size) := by
  intro r hr e
  obtain ⟨hk,j,hj,eq⟩ := (f.image l).label_spec l hr e
  exact ⟨j,read (p.cosetLabels F G p.size) r,hj,hk,eq⟩

#print axioms Hom.identity
#print axioms Hom.image
#print axioms Hom.covering

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
