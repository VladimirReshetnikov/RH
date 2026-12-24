import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportIntegral

/-! # A binary term for the projected product over an orbit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct (orbitProduct subst_orbitProduct)
open RationalMatrixAlgebra (matMul subst_matMul)

variable {p q : OrderProgram} {S P n X : PTm 1}

def cyclicValue (p q : OrderProgram) (S P n X : PTm 1) :=
  transportValue p q P (orbitProduct p.enlarged.E p.enlarged.e S p.d X n)

/-- A binary term reading the input vector in slot zero and the original parameters in slot one. -/
def cyclicReader (p q : OrderProgram) (S P n : PTm 1) : PTm 2 :=
  let up (V : PTm 1) := inst1 V (var 1)
  let Z := orbitProduct (up p.enlarged.E) (up p.enlarged.e) (up S) (up p.d) (var 0) (up n)
  divideVector (matMul (up (transportNum p q P)) Z (up q.d) (up p.d) one)
    (up q.d) (up (transportDen p q))

theorem cyclicReader_at (p q : OrderProgram) (S P n X : PTm 1) :
    inst2 (cyclicReader p q S P n) X (var 0) = cyclicValue p q S P n X := by
  change Syn.subst ![X,var 0] (cyclicReader p q S P n) = _
  simp only [cyclicReader,cyclicValue,transportValue,subst_divideVector,subst_matMul,
    subst_orbitProduct,InductTactics.subst_one,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

#print axioms cyclicReader_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
