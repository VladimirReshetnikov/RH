import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitPadding
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionPeriod
import IPRADerivations.Foundations.GeneratedModels.BoxPaddingSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Realizing a single monomial in the last row of a period -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory padBox firstWeight box_sum_pad)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)
open RationalCyclicProduct (orbitProduct orbitProduct_zero orbitProduct_succ)
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_right subst_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

theorem PeriodicAction.orbitProduct_one (t : PeriodicAction M x p S n) (v : PTm 1) :
    matEq (orbitProduct p.E p.e S p.d v one) v p.d one ∈ theory M x := by
  ipra_derive [ord := t.source,u := t.unit]
  have base := matEq_trans (matMul_congr_right S p.d p.d one (orbitProduct_zero p.E p.e S p.d v)) u
  refine matEq_trans (orbitProduct_succ p.E p.e S p.d v zero) ?_
  ipra_alg_expr ord.andE₁.andE₁ with [base]
  rw [base,_root_.mul_one]

theorem PeriodicAction.single_weight (t : PeriodicAction M x p S n) (A : PTm 3) (q : PTm 1) :
    (boxSum (padBox A (pred n)) n q (var 0) ≐ firstWeight A q (var 0)) ∈ theory M x := by
  ipra_derive [e := t.succ_pred,h := box_sum_pad (M := M) (x := x) A (pred n) one q]
  have len := (e.eqTrans (succ_eq_add_one (pred n))).eqSymm
  ipra_rw [len] at h using [subst_boxSum]
  exact h.eqTrans (one_mul _)

theorem PeriodicAction.single_product (t : PeriodicAction M x p S n) (V : PTm 2)
    (A : PTm 3) (q : PTm 1) :
    matEq (orbitMonomial V (padBox A (pred n)) p.E p.e S p.d q n (var 0))
      (monomial V A p.E p.e p.d q zero (var 0)) p.d one ∈ theory M x := by
  ipra_derive [e := t.succ_pred,h := t.orbitMonomial_pad V A (pred n) one q,
    a := t.orbitProduct_one (monomial V A p.E p.e p.d q zero (var 0))]
  have len := (e.eqTrans (succ_eq_add_one (pred n))).eqSymm
  ipra_rw [len] at h using [subst_matEq,subst_orbitMonomial]
  exact matEq_trans h a

#print axioms PeriodicAction.orbitProduct_one
#print axioms PeriodicAction.single_weight
#print axioms PeriodicAction.single_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
