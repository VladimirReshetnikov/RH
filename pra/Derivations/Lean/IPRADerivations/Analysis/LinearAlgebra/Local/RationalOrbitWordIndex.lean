import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWordFormula
import IPRADerivations.Foundations.GeneratedModels.BoxCodePair

/-! # Bounded search for a balanced orbit word -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (leastAt subst_pack)
open LeanProofs.IPRA.Foundations.GeneratedModels (boxPairLimit subst_boxPairLimit)

def orbitWordIndex (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) : PTm 2 :=
  leastAt (orbitFormula p S n q V H)
    (boxPairLimit (inst1 n (var 1)) (inst1 q (var 1)) (succ (inst2 H (var 0) (var 1))))
    ![var 0,var 1]

def orbitTest (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) : PTm 2 :=
  monus (succ (inst2 (orbitWordIndex p S n q V H) (var 0) (var 1)))
    (boxPairLimit (inst1 n (var 1)) (inst1 q (var 1)) (succ (inst2 H (var 0) (var 1))))

theorem orbitWordIndex_at (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) (v : PTm 1) :
    read (orbitWordIndex p S n q V H) v =
      leastAt (orbitFormula p S n q V H) (boxPairLimit n q (succ (read H v))) ![v,var 0] := by
  change Syn.subst ![v,var 0] (orbitWordIndex p S n q V H) = _
  simp only [orbitWordIndex,leastAt,wit,Search.mu,subst_ap2,subst_pack,subst_boxPairLimit,
    PTm.subst_succ,subst_inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var,TranslationTable.read]
  congr 2
  funext j
  fin_cases j <;> rfl

theorem orbitTest_at (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) (v : PTm 1) :
    (read (orbitTest p S n q V H) v ≐ zero) =
      lt (read (orbitWordIndex p S n q V H) v) (boxPairLimit n q (succ (read H v))) := by
  change (Syn.subst ![v,var 0] (orbitTest p S n q V H) ≐ zero) = _
  simp only [orbitTest,TranslationTable.read,lt,le,PTm.subst_monus,PTm.subst_succ,
    subst_boxPairLimit,subst_inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

#print axioms orbitWordIndex_at
#print axioms orbitTest_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
