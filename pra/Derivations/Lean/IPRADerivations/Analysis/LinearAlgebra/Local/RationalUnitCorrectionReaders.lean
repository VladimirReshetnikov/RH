import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCorrection

/-! # Read corrected links and representatives by a common program -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (orbitProduct subst_orbitProduct)
open RationalStarAlgebraTraceForm (subst_algMul)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B η θ v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z K : PTm 2}

/-- Read both units and a tentative solution from one input, then
apply the kernel norm lift to the remaining discrepancy. -/
def correctionReader (p : OrderProgram) (S n : PTm 1) (K A C W : PTm 2) : PTm 2 :=
  let up (t : PTm 1) : PTm 2 := inst1 t (var 1)
  let val (T : PTm 2) : PTm 2 := inst2 T (var 0) (var 1)
  let E := up p.E
  let e := up p.e
  let d := up p.d
  let r := algMul E d (val A) (orbitProduct E e (up S) d (val W) (up n))
  let δ := algMul E d (val C) (unitInverse E e d r)
  algMul E d (val W) (inst2 K δ (var 1))

theorem correctionReader_at (p : OrderProgram) (S n : PTm 1) (K A C W : PTm 2) (i : PTm 1) :
    read (correctionReader p S n K A C W) i =
      correctedUnit p S n K (read A i) (read C i) (read W i) := by
  change Syn.subst ![i,var 0] (correctionReader p S n K A C W) = _
  simp only [correctionReader,correctedUnit,unitRatio,TranslationTable.read,subst_algMul,subst_unitInverse,
    subst_orbitProduct,subst_inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

def correctedRow (p : OrderProgram) (S n : PTm 1) (K Z : PTm 2) :=
  let e : PTm 2 := inst1 p.e (var 1)
  correctionReader p S n K e e Z

theorem correctedRow_at (p : OrderProgram) (S n : PTm 1) (K Z : PTm 2) (i : PTm 1) :
    read (correctedRow p S n K Z) i = correctedUnit p S n K p.e p.e (read Z i) := by
  have e : read (inst1 p.e (var 1)) i = p.e := by
    change Syn.subst ![i,var 0] (inst1 p.e (var 1)) = _
    simp only [subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  unfold correctedRow
  rw [correctionReader_at,e]

#print axioms correctionReader_at
#print axioms correctedRow_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
