import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagLaws
import IPRADerivations.Foundations.GeneratedModels.GraphCover

/-! # Covering a graph by the tag image of ideal classes

A seed row realizes each pair of tags occurring on an active class.
The same finite table therefore covers the graph and the extra point. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations
open ModelCompleteness (PRAModel)
open GeneratedModels (theory)

def Occurs (b : ClassImage) (M : PRAModel) (x : M.V) (y r : PTm 1) : Prop :=
  ∃ a, b.Live M x a ∧ (y ≐ inst2 b.F a (var 0)) ∈ theory M x ∧
    (r ≐ inst2 b.G a (var 0)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {b : ClassImage} {V : PTm 2} {n w y r : PTm 1}

theorem Occurs.hasPair (h : b.Occurs M x y r)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) :
    BoundedClasses.hasPair M x (b.column b.F) (b.column b.G) b.rows (var 0) y r := by
  obtain ⟨a,on,f,g⟩ := h
  have s := ipra_fact [ord,on] => seed_spec ord on
  refine ⟨b.seed a,ipra_fact [s] => s.andE₁,?_,?_⟩
  · rw [column_at]
    exact ipra_fact [s,f] => f.eqTrans (congrInst2 b.F s.andE₂.eqSymm (.eqRefl _))
  · rw [column_at]
    exact ipra_fact [s,g] => g.eqTrans (congrInst2 b.G s.andE₂.eqSymm (.eqRefl _))

theorem graph_covered (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (cap : le b.card n ∈ theory M x)
    (rows : ∀ i, lt i n ∈ theory M x → b.Occurs M x (inst2 V i w) i)
    (point : b.Occurs M x y r) :
    BoundedClasses.graphCovered M x V n w y r :=
  ⟨b.column b.F,b.column b.G,b.rows,var 0,cap,
    fun i hi => (rows i hi).hasPair ord,point.hasPair ord⟩

#print axioms Occurs.hasPair
#print axioms graph_covered

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
