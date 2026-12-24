import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitSingle
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelChange

/-! # A ratio of rows of equal weight belongs to the balanced subgroup -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory padBox firstWeight)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- The columns indexed by the second coordinate are units. -/
def SeedUnits (M : PRAModel) (x : M.V) (p : OrderProgram) (V : PTm 2) (q : PTm 1) : Prop :=
  ∀ j, lt j q ∈ theory M x → UnitColumn M x p (inst2 V j (var 0))

def rowRatio (p : OrderProgram) (V : PTm 2) (A B : PTm 3) (q : PTm 1) :=
  unitRatio p (monomial V B p.E p.e p.d q zero (var 0)) (monomial V A p.E p.e p.d q zero (var 0))

theorem SeedUnits.row_ratio (u : SeedUnits M x p V q)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (A B : PTm 3) :
    UnitColumn M x p (rowRatio p V A B q) ∧
    matEq (algMul p.E p.d (rowRatio p V A B q) (monomial V B p.E p.e p.d q zero (var 0)))
      (monomial V A p.E p.e p.d q zero (var 0)) p.d one ∈ theory M x :=
  (monomial_unit ord B zero u).ratio (monomial_unit ord A zero u) ord

theorem SeedUnits.balanced_row (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (eq : (firstWeight A q (var 0) ≐ firstWeight B q (var 0)) ∈ theory M x) :
    BalancedOrbit M x p S n q V (rowRatio p V A B q) := by
  refine ⟨padBox A (pred n),padBox B (pred n),?_,?_⟩
  · ipra_derive [eq,l := t.single_weight A q,r := t.single_weight B q]
    exact l.eqTrans (eq.eqTrans r.eqSymm)
  ipra_derive [ord := t.source,h := (u.row_ratio t.source A B).2,
    l := t.single_product V A q,r := t.single_product V B q]
  ipra_alg_expr ord.andE₁.andE₁ with [l,r,h]
  rw [l,r,h]

#print axioms SeedUnits.row_ratio
#print axioms SeedUnits.balanced_row

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
