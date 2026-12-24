import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitWordList
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # A bounded search for a unit with prescribed orbit product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt subst_pack)
open RationalColumnSearch (count subst_count)
open RationalCyclicProduct (orbitProduct subst_orbitProduct)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalOrthogonalBasis (matEqB formula_matEqB)

def liftFormula (p : OrderProgram) (S n : PTm 1) (D B : PTm 2) : BFm 3 :=
  let up (t : PTm 1) : PTm 3 := inst1 t (var 2)
  let w := unitWord (up p.E) (up p.e) (up p.d) (inst2 B (var 1) (var 2)) (var 0)
  .and (.eq (inst2 D w (var 2)) zero)
    (matEqB (orbitProduct (up p.E) (up p.e) (up S) (up p.d) w (up n)) (var 1) (up p.d) one)

def liftIndex (p : OrderProgram) (S n : PTm 1) (D B : PTm 2) : PTm 2 :=
  leastAt (liftFormula p S n D B)
    (count (inst1 p.d (var 1)) (inst2 B (var 0) (var 1))) ![var 0,var 1]

def liftWord (p : OrderProgram) (S n : PTm 1) (D B : PTm 2) : PTm 2 :=
  let up (t : PTm 1) : PTm 2 := inst1 t (var 1)
  unitWord (up p.E) (up p.e) (up p.d) (inst2 B (var 0) (var 1))
    (inst2 (liftIndex p S n D B) (var 0) (var 1))

theorem liftFormula_at (p : OrderProgram) (S n : PTm 1) (D B : PTm 2) (v j : PTm 1) :
    (formula (liftFormula p S n D B)).subst (Fin.cons j ![v,var 0]) =
      ((read D (read (unitWords p (read B v)) j) ≐ zero) ⋏
        matEq (orbitProduct p.E p.e S p.d (read (unitWords p (read B v)) j) n) v p.d one) := by
  have args : (Fin.cons j ![v,var 0] : Fin 3 → PTm 1) = ![j,v,var 0] := by funext k; fin_cases k <;> rfl
  rw [args,unitWords_at]
  simp only [liftFormula,formula_matEqB,formula,Fm.subst_and,Fm.subst_eq,subst_matEq,
    subst_orbitProduct,subst_unitWord,subst_inst2,subst_inst1,PTm.subst_zero,InductTactics.subst_one,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var,TranslationTable.read]

theorem liftIndex_at (p : OrderProgram) (S n : PTm 1) (D B : PTm 2) (v : PTm 1) :
    read (liftIndex p S n D B) v =
      leastAt (liftFormula p S n D B) (count p.d (read B v)) ![v,var 0] := by
  change Syn.subst ![v,var 0] (liftIndex p S n D B) = _
  simp only [liftIndex,leastAt,wit,Search.mu,subst_ap2,subst_pack,subst_count,subst_inst2,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var,TranslationTable.read]
  congr 2
  funext j
  fin_cases j <;> rfl

theorem liftWord_at (p : OrderProgram) (S n : PTm 1) (D B : PTm 2) (v : PTm 1) :
    read (liftWord p S n D B) v =
      read (unitWords p (read B v)) (read (liftIndex p S n D B) v) := by
  rw [unitWords_at]
  change Syn.subst ![v,var 0] (liftWord p S n D B) = _
  simp only [liftWord,TranslationTable.read,subst_unitWord,subst_inst2,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

#print axioms liftFormula_at
#print axioms liftIndex_at
#print axioms liftWord_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
