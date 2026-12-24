import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCancellation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedSubgroup
import IPRADerivations.Foundations.GeneratedModels.BoxMonus

/-! # Cancelling common exponents from a ratio of orbit products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory box_monus_at)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- Subtracting the common part of two exponent tables preserves their ratio. -/
theorem SeedUnits.compress_product (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x) :
    matEq (orbitMonomial V (monus A B) p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V (monus B A) p.E p.e S p.d q n (var 0)))
      p.d one ∈ theory M x := by
  have e := orbitMonomial_congr p.E p.e S p.d V (k := n) (q := q)
    (fun i j _ _ => box_monus_at (M := M) (x := x) A B i j (var 0))
  apply (t.orbitMonomial_unit B n u).cancel_right t.source
  ipra_derive [ord := t.source,hp,e,l := t.orbitMonomial_add V (monus A B) B q n (var 0),
    r := t.orbitMonomial_add V (monus B A) A q n (var 0)]
  ipra_alg_expr ord.andE₁.andE₁ with [l,r,e,hp]
  rw [← l,e,r,hp]
  ring

#print axioms SeedUnits.compress_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
