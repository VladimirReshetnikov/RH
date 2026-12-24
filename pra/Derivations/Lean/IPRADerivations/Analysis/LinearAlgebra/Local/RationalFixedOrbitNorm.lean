import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedOrbitRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCancellation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductScale

/-! # Taking the norm of the first-row ratio -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2150000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (orbitProduct orbitProduct_congr orbitProduct_mul)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

theorem SeedUnits.row_norm (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n) (A B : PTm 3) :
    matEq (algMul p.E p.d (orbitProduct p.E p.e S p.d (rowRatio p V A B q) n)
        (orbitProduct p.E p.e S p.d (monomial V B p.E p.e p.d q zero (var 0)) n))
      (orbitProduct p.E p.e S p.d (monomial V A p.E p.e p.d q zero (var 0)) n)
      p.d one ∈ theory M x := by
  ipra_derive [ord := t.source,act := t.action,h := (u.row_ratio t.source A B).2]
  exact matEq_trans (orbitProduct_mul n _ _ ord.andE₁.andE₁ act)
    (orbitProduct_congr p.E p.e S n h)

/-- The orbit product of the first-row ratio recovers the fixed unit,
even for a representation with unequal total weights. -/
theorem OrbitGapBound.norm_row_ratio (u : SeedUnits M x p V q)
    (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x) :
    matEq (orbitProduct p.E p.e S p.d (rowRatio p V A B q) n) v p.d one ∈ theory M x := by
  have col := t.orbitMonomial_unit B n u
  have den := ((monomial_unit t.source B zero u).orbit t).column
  apply (col.mul den t.source).cancel_right t.source
  ipra_derive [ord := t.source,hp,e := b.fixed_products t a hp,ratio := u.row_norm t A B]
  ipra_alg_expr ord.andE₁.andE₁ with [hp,e,ratio]
  rw [_root_.mul_left_comm,ratio,← e,← _root_.mul_assoc,← hp]

#print axioms SeedUnits.row_norm
#print axioms OrbitGapBound.norm_row_ratio

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
