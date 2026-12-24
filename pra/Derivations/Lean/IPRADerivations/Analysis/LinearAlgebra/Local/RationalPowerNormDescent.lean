import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedPowerGap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNormDescent
import IPRADerivations.Algebra.FiniteAlgebra.TranslationProductExchange

/-! # Descent from shifted cosets to the norm image on fixed units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read NormCycle)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n g v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z K : PTm 2}

theorem UnitProjection.norm_descent (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (h : NormCycle M x R F J g n) (gap : FixedPowerGap M x p S n π J) :
    NormDescent M x p S R F (R.extension F J) π (n * R.size) := by
  intro η θ a b same
  obtain ⟨i,hi,e⟩ := same
  have l := d.group
  have f := d.product
  obtain ⟨r,u,hr,hu,row⟩ := TranslationTable.extension_cases l f (J := J)
    (fun {_} _ => h.into _) hi
  have left : FixedImage M x p S π (read π η) := ⟨η,a,by ipra_derive []; exact .eqRefl _⟩
  have right : FixedImage M x p S π (read π θ) := ⟨θ,b,by ipra_derive []; exact .eqRefl _⟩
  have eq : (R.mul (read J r) (R.mul (read π η) (read F u)) ≐ read π θ) ∈ theory M x := by
    ipra_derive [e,row,swap := l.left_comm (h.into r) (d.into a.column) (f.into hu)]
    exact ipra_chain [swap,congrInst3 R.op (.eqRefl _) row.eqSymm (.eqRefl (var 0)),e]
  have zero := gap hr ((left.mul (d.norm_image t hu) d t).factor right d t (h.into r) eq)
  refine ⟨u,hu,?_⟩
  ipra_derive [eq,zero,id := h.start,one := l.left (l.closed (d.into a.column) (f.into hu))]
  have z := (congrInst2 J zero (.eqRefl (var 0))).eqTrans id
  exact ipra_chain [← one,congrInst3 R.op z.eqSymm (.eqRefl _) (.eqRefl (var 0)),eq]

#print axioms UnitProjection.norm_descent

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
