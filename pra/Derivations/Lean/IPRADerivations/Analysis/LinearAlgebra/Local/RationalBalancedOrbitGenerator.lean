import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedGap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedFixedClass
import IPRADerivations.Foundations.GeneratedModels.BoxSingleWeight

/-! # A distinguished unit for the balanced subgroup -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory singleBox firstWeight_single)
open LeanProofs.IPRA.RectangularSums (subst_boxSum)
open RationalMatrixAlgebra (subst_matEq matMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- The monomial supported on the first seed has a fixed class, but
no proper nonempty orbit prefix can represent a fixed unit. -/
theorem SeedUnits.distinguished (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (b : OrbitGapBound M x p S n q V H) (pos : le one q ∈ theory M x) :
    let g := monomial V singleBox p.E p.e p.d q zero (var 0)
    let R := UnitCoset M x p (BalancedOrbit M x p S n q V)
    UnitColumn M x p g ∧ R (matMul S g p.d p.d one) g ∧ UnitOrbitGap M x p S n g R :=
  ⟨monomial_unit t.source singleBox zero u,u.row_class t singleBox,
    b.prefix_gap t (firstWeight_single pos)⟩

#print axioms SeedUnits.distinguished

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
