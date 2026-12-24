import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerComplement
import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerMembership
import IPRADerivations.Algebra.FiniteAlgebra.TranslationExtensionProduct

/-! # The first n powers times the image of F form a subgroup -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G H J : PTm 2}
variable {a b i j k r s u v w B c n g t : PTm 1}

theorem NormCycle.inverse (h : NormCycle M x p F J g n) (l : Group M x p) (f : Hom M x p F)
    (hi : lt i (n * p.size) ∈ theory M x) :
    ∃ j, lt j (n * p.size) ∈ theory M x ∧
      (p.mul (read (p.extension F J) i) (read (p.extension F J) j) ≐ p.e) ∈ theory M x := by
  obtain ⟨r,u,hr,hu,row⟩ := extension_cases l f (J := J) (fun {_} _ => h.into _) hi
  obtain ⟨s,a,hs,ha,e⟩ := h.complement l f hr
  obtain ⟨b,hb,inv⟩ := (f.image l).inverse ha
  obtain ⟨v,hv,u'⟩ := l.divide hu hb
  obtain ⟨j,hj,col⟩ := extension_row l f (J := J) (fun {_} _ => h.into _) hs hv
  refine ⟨j,hj,?_⟩
  have swap := l.exchange (h.into r) (f.into hu) (h.into s) (f.into hv)
  ipra_derive [row,col,swap,e,inv,u',m := f.map hu hv]
  have z := m.eqSymm.eqTrans (congrInst2 F u' (.eqRefl (var 0)))
  exact ipra_chain [congrInst3 p.op row col (.eqRefl (var 0)),swap,
    congrInst3 p.op e z (.eqRefl (var 0)),inv]

theorem NormCycle.subgroup (h : NormCycle M x p F J g n) (l : Group M x p) (f : Hom M x p F) :
    Subgroup M x p (p.extension F J) (n * p.size) := by
  refine ⟨fun hi => h.into_extension l f hi,?_,fun hi hj => h.product l f hi hj,
    fun hi => h.inverse l f hi⟩
  obtain ⟨i,hi,e⟩ := h.contains l f l.identity
  exact ⟨i,hi,ipra_fact [e,u := f.identity l] => e.eqTrans u⟩

#print axioms NormCycle.inverse
#print axioms NormCycle.subgroup

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
