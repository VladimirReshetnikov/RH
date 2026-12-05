import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity

/-! The actual cumulative coefficient matrix for the original carrying prefix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefix

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCarryPrefix (subst_carryColumn)
open HeckeColengthColumnPrefix (carryColumnPrefix subst_carryColumnPrefix)
open HeckeColengthPivotSelection (carryColumn)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct)

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The next original coefficient matrix acts on the accumulated
coefficient witness, with its pivot taken from the actual source stage. -/
def coefficientCarryStep (P C A p E m i K : PTm k) : PTm k :=
  let B := carryColumnPrefix P C A p E m i
  let M := carryColumn P C B (pw p (entry E i)) m i
  residueMatrixProduct P C M K m
ipra_subst coefficientCarryStep [subst_carryColumnPrefix, subst_carryColumn, subst_residueMatrixProduct,
  pw, subst_ap2, subst_entry]

private def coefficientData (P C A p E m : PTm k) : PTm k := pairVector 5 ![P,C,A,p,E,m]
ipra_subst coefficientData [pairVector, subst_pairT]

private def coefficientBase : PTm 1 := residueIdentity (pairVectorField 5 (var 0) 0) (pairVectorField 5 (var 0) 5)
private def coefficientStep : PTm 3 :=
  let x := var 2
  coefficientCarryStep (pairVectorField 5 x 0) (pairVectorField 5 x 1) (pairVectorField 5 x 2)
    (pairVectorField 5 x 3) (pairVectorField 5 x 4) (pairVectorField 5 x 5) (var 0) (var 1)

/-- Multiply the actual successive coefficient matrices, starting with
the original packet's identity. -/
def carryCoefficientPrefix (P C A p E m N : PTm k) : PTm k :=
  ap2 (rec2 coefficientBase coefficientStep) N (coefficientData P C A p E m)
ipra_subst carryCoefficientPrefix [subst_ap2, subst_coefficientData]

theorem carry_coefficient_prefix_zero (P C A p E m : PTm k) :
    Γ ⊢[PRAAx] carryCoefficientPrefix P C A p E m zero ≐ residueIdentity P m := by
  refine (rec2_zero coefficientBase coefficientStep (coefficientData P C A p E m)).eqTrans ?_
  have get := pairVectorField_eq (Γ := Γ) 5 ![P,C,A,p,E,m] (.eqRefl _)
  simp only [coefficientData, coefficientBase, subst_residueIdentity, subst_pairVectorField,
    Syn.subst_var, Matrix.cons_val_zero]
  ipra_congr (residueIdentity (var 0) (var 1) : PTm 2) with [get 0, get 5]

theorem carry_coefficient_prefix_succ (P C A p E m i : PTm k) :
    Γ ⊢[PRAAx] carryCoefficientPrefix P C A p E m (succ i) ≐
      coefficientCarryStep P C A p E m i (carryCoefficientPrefix P C A p E m i) := by
  refine (rec2_succ coefficientBase coefficientStep i (coefficientData P C A p E m)).eqTrans ?_
  have get := pairVectorField_eq (Γ := Γ) 5 ![P,C,A,p,E,m] (.eqRefl _)
  simp only [coefficientData, carryCoefficientPrefix, coefficientStep, subst_coefficientCarryStep,
    subst_pairVectorField, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (coefficientCarryStep (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [get 0, get 1, get 2, get 3, get 4, get 5, .eqRefl i, .eqRefl _]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefix
