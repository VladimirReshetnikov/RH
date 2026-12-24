import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductSingle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicConjugation
import IPRADerivations.Foundations.GeneratedModels.BoxCellWeight

/-! # A single exponent one selects one seed -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cellBox cellBox_at)
open RationalCyclicAction (period_multiple subst_power)
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_left matMul_congr_right
  matMul_id_left subst_matEq)
open RationalStarAlgebraTraceForm (algCoords_regRep regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}

theorem monomial_single (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (V : PTm 2) (i : PTm 1) {j q : PTm 1} (hj : lt j q ∈ theory M x) :
    matEq (monomial V (cellBox i j) p.E p.e p.d q i (var 0))
      (inst2 V j (var 0)) p.d one ∈ theory M x := by
  have hit : matEq (inst2 (seedFactor V (cellBox i j)) j (seedData p.E p.e p.d i (var 0)))
      (inst2 V j (var 0)) p.d one ∈ theory M x := by
    ipra_derive [ord]
    ipra_rw [seedFactor_at V (cellBox i j) p.E p.e p.d i j (var 0)] using [subst_matEq]
    rw [cellBox_at]
    ipra_rw [eqb_of_eq (.eqRefl i),eqb_of_eq (.eqRefl j),one_mul one]
      using [subst_matEq,subst_powerValue]
    let v := inst2 V j (var 0)
    exact ipra_chain matEq_trans [
      powerValue_succ p.E p.e p.d v zero,
      matMul_congr_right (regRep p.E p.d v) p.d p.d one (powerValue_zero p.E p.e p.d v),
      algCoords_regRep p.E p.e p.d v ord.andE₁.andE₁.andE₁]
  have t := identity_action ord
  have h := t.actionProduct_single hj (seed_identity p.E p.e p.d i (var 0)) hit (by
    intro k _ off
    ipra_derive [off]
    ipra_rw [seedFactor_at V (cellBox i j) p.E p.e p.d i k (var 0)] using [subst_matEq]
    rw [cellBox_at]
    ipra_rw [mul_eq_zero_of_right (a := eqb i i) (eqb_of_ne off)]
      using [subst_matEq,subst_powerValue]
    exact powerValue_zero _ _ _ _)
  ipra_derive [h,per := t.period]
  have id := period_multiple (monus q (succ j)) per
  ipra_rw [Common.mul_one_right] at id using [subst_matEq,subst_power]
  exact matEq_trans h (matEq_trans (matMul_congr_left _ p.d p.d one id) (matMul_id_left _ _ _))

#print axioms monomial_single

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
