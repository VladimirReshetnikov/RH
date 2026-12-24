import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWordIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRowRead

/-! # Reading the first-row ratio from the least orbit word -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open LeanProofs.IPRA.Foundations.GeneratedModels (boxData subst_boxData boxSeed leftDigits rightDigits)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

def orbitLiftWord (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) : PTm 2 :=
  let up (t : PTm 1) : PTm 2 := inst1 t (var 1)
  let y := boxData (up q) (succ (inst2 H (var 0) (var 1)))
    (inst2 (orbitWordIndex p S n q V H) (var 0) (var 1)) (var 1)
  let F (D : PTm 3) := monomial (boxSeed V) D (up p.E) (up p.e) (up p.d) (up q) zero y
  algMul (up p.E) (up p.d) (F leftDigits)
    (unitInverse (up p.E) (up p.e) (up p.d) (F rightDigits))

theorem orbitLiftWord_at (p : OrderProgram) (S n q : PTm 1) (V H : PTm 2) (v : PTm 1) :
    read (orbitLiftWord p S n q V H) v =
      wordRatio p V q (succ (read H v)) (read (orbitWordIndex p S n q V H) v) := by
  change Syn.subst ![v,var 0] (orbitLiftWord p S n q V H) = _
  simp only [orbitLiftWord,wordRatio,unitRatio,TranslationTable.read,subst_algMul,subst_unitInverse,
    subst_monomial,subst_boxData,PTm.subst_zero,PTm.subst_succ,subst_inst2,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

#print axioms orbitLiftWord_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
