import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomialProduct

/-! # The quotient of two orbit monomials of equal weight -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq matEq_symm)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q : PTm 1}

def tableRatio (p : OrderProgram) (S n q : PTm 1) (V : PTm 2) (A B : PTm 3) :=
  unitRatio p (orbitMonomial V B p.E p.e S p.d q n (var 0))
    (orbitMonomial V A p.E p.e S p.d q n (var 0))

theorem SeedUnits.table_ratio (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (A B : PTm 3) :
    UnitColumn M x p (tableRatio p S n q V A B) ∧
    matEq (algMul p.E p.d (tableRatio p S n q V A B)
      (orbitMonomial V B p.E p.e S p.d q n (var 0)))
      (orbitMonomial V A p.E p.e S p.d q n (var 0)) p.d one ∈ theory M x :=
  (t.orbitMonomial_unit B n u).ratio (t.orbitMonomial_unit A n u) t.source

theorem SeedUnits.balanced_ratio (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    {A B : PTm 3} (eq : (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x) :
    BalancedOrbit M x p S n q V (tableRatio p S n q V A B) :=
  ⟨A,B,eq,ipra_fact [link := (u.table_ratio t A B).2] => matEq_symm link⟩

#print axioms SeedUnits.table_ratio
#print axioms SeedUnits.balanced_ratio

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
