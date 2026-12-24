import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRead
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # A bounded formula for a balanced orbit witness encoded by one word -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff boxData subst_boxData
  boxSeed leftDigits rightDigits)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalOrthogonalBasis (matEqB formula_matEqB)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

/-- The variables are the candidate word, the unit and the common parameter. -/
def orbitFormula (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) : BFm 3 :=
  let up (t : PTm 1) : PTm 3 := inst1 t (var 2)
  let y := boxData (up q) (succ (inst2 H (var 1) (var 2))) (var 0) (var 2)
  let value (A : PTm 3) :=
    orbitMonomial (boxSeed V) A (up p.E) (up p.e) (up S) (up p.d) (up q) (up n) y
  .and (.eq (boxSum leftDigits (up n) (up q) y) (boxSum rightDigits (up n) (up q) y))
    (matEqB (value leftDigits) (algMul (up p.E) (up p.d) (var 1) (value rightDigits))
      (up p.d) one)

theorem orbitFormula_at (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) (v w : PTm 1) :
    (formula (orbitFormula p S n q V H)).subst (Fin.cons w ![v,var 0]) =
      let y := boxData q (succ (read H v)) w (var 0)
      (boxSum leftDigits n q y ≐ boxSum rightDigits n q y) ⋏
        matEq (orbitMonomial (boxSeed V) leftDigits p.E p.e S p.d q n y)
          (algMul p.E p.d v (orbitMonomial (boxSeed V) rightDigits p.E p.e S p.d q n y))
          p.d one := by
  have args : (Fin.cons w ![v,var 0] : Fin 3 → PTm 1) = ![w,v,var 0] := by
    funext k; fin_cases k <;> rfl
  rw [args]
  simp only [orbitFormula,formula_matEqB,formula,Fm.subst_and,Fm.subst_eq,subst_matEq,
    subst_algMul,subst_orbitMonomial,subst_boxSum,subst_boxData,subst_inst2,subst_inst1,
    PTm.subst_succ,one,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var,TranslationTable.read]

theorem orbitFormula_iff {M : PRAModel} {x : M.V} (p : OrderProgram) (S n q : PTm 1)
    (V H : PTm 2) (v w : PTm 1) :
    (formula (orbitFormula p S n q V H)).subst (Fin.cons w ![v,var 0]) ∈ theory M x ↔
      OrbitRead M x p S n q V v (succ (read H v)) w := by
  simp only [orbitFormula_at,mem_and_iff,OrbitRead]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.weight,h.product⟩⟩

#print axioms orbitFormula_at
#print axioms orbitFormula_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
