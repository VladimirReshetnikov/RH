import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerFull
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDenominator
import IPRADerivations.Foundations.AdmissibleMinimum

/-! # Searching the class list by stabilizer index

Score each active representative by the absolute determinant of its
scaled stabilizer basis. The class of the order seeds the search. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.AdmissibleMinimum (choose)
open RationalIntegralAdjugate (weight subst_weight)
open RationalMatrixAlgebra (identityMat)

private def param (x : PTm 1) : PTm 2 := inst1 x (var 1)

def stabilizerScore (E d D : PTm 1) : PTm 2 :=
  weight (stage (param E) (classBasis (param d) (param D) (var 0))
    (param d) (classDenominator (param d) (param D)) (param d)) (param d)

def stabilizerActive (E e d D : PTm 1) : PTm 2 :=
  classBit (param E) (param e) (param d) (param D) (var 0)

theorem stabilizerScore_at (E d D i : PTm 1) :
    inst2 (stabilizerScore E d D) i (var 0) =
      weight (stage E (classBasis d D i) d (classDenominator d D) d) d := by
  simp only [inst2,stabilizerScore,param,subst_weight,subst_stage,subst_classBasis,
    subst_classDenominator,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem stabilizerActive_at (E e d D i : PTm 1) :
    inst2 (stabilizerActive E e d D) i (var 0) = classBit E e d D i := by
  simp only [inst2,stabilizerActive,param,subst_classBit,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

def stabilizerIndex (E e d D : PTm 1) :=
  choose (stabilizerScore E d D) (stabilizerActive E e d D)
    (classIndex E e d D (identityMat d)) (classLimit d D) (var 0)

#print axioms stabilizerScore_at
#print axioms stabilizerActive_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
