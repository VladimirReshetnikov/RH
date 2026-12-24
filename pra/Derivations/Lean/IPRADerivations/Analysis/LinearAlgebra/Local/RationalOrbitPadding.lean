import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialZero
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductBlock
import IPRADerivations.Foundations.GeneratedModels.BoxPadding

/-! # Orbit products of tables with leading zero rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory padBox padBox_after padBox_before)
open RationalCyclicProduct (actionProduct_block actionProduct_constant orbitProduct)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matEq_of_eq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

private theorem padded_factor (V : PTm 2) (A : PTm 3) (E e d q : PTm 1) {k i : PTm 1}
    (hi : le k i ∈ theory M x) :
    matEq (inst2 (orbitRow V (padBox A k)) i (orbitData E e d q (var 0)))
      (monomial V A E e d q zero (var 0)) d one ∈ theory M x := by
  have row := monomial_congr E e d V (q := q) (fun j _ => padBox_after A j hi)
  ipra_derive [row]
  exact matEq_trans (matEq_of_eq (orbitRow_at V (padBox A k) E e d q i (var 0))) row

theorem orbitMonomial_repeat (V : PTm 2) (A : PTm 3) (E e S d q r : PTm 1) :
    matEq (orbitMonomial V (padBox A zero) E e S d q r (var 0))
      (orbitProduct E e S d (monomial V A E e d q zero (var 0)) r) d one ∈ theory M x := by
  apply actionProduct_constant
  intro i _
  apply padded_factor
  ipra_derive []
  exact zero_le i

/-- Leading zero rows contribute the identity. The remaining rows run
the ordinary orbit product of the first monomial for exactly r steps. -/
theorem PeriodicAction.orbitMonomial_pad (t : PeriodicAction M x p S n)
    (V : PTm 2) (A : PTm 3) (k r q : PTm 1) :
    matEq (orbitMonomial V (padBox A k) p.E p.e S p.d q (k+r) (var 0))
      (orbitProduct p.E p.e S p.d (monomial V A p.E p.e p.d q zero (var 0)) r)
      p.d one ∈ theory M x := by
  have start := t.orbitMonomial_zero V (A := padBox A k) (k := k) (q := q) (z := var 0)
    (fun _ j hi _ => padBox_before A j hi)
  have cut := actionProduct_block (B := orbitRow V (padBox A zero)) (k := r)
    (ipra_fact [start] => matEq_symm start) (by
      intro i _
      have f {l j : PTm 1} (hj : le l j ∈ theory M x) := padded_factor V A p.E p.e p.d q hj
      have left : le (zero : PTm 1) i ∈ theory M x := by
        ipra_derive []
        exact zero_le _
      have right : le k (k+i) ∈ theory M x := by
        ipra_derive []
        exact le_add_right _ _
      ipra_derive [l := f left,r := f right]
      exact matEq_trans l (matEq_symm r))
  ipra_derive [cut,h := orbitMonomial_repeat (M := M) (x := x) V A p.E p.e S p.d q r]
  exact matEq_trans (matEq_symm cut) h

#print axioms orbitMonomial_repeat
#print axioms PeriodicAction.orbitMonomial_pad

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
