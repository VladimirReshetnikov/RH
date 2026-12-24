import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit

/-! # Transporting pairs of evaluation rows by powers of an integral matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicAction (power subst_power)
open RationalIntegralBlocks (integerRect integer_mul integer_power)
open RationalMatrixAlgebra (matMul subst_matMul)

/-- The first index selects a power and the second selects a base row. -/
def orbitRows (U : PTm 2) (S d : PTm 1) : PTm 3 :=
  let m := inst1 d (var 2)
  matMul (inst2 U (var 1) (var 2)) (power (inst1 S (var 2)) m (var 0)) one m m

@[simp] theorem orbitRows_at (U : PTm 2) (S d k l : PTm 1) :
    inst3 (orbitRows U S d) k l (var 0) =
      matMul (inst2 U l (var 0)) (power S d k) one d d := by
  simp only [inst3,orbitRows,subst_matMul,subst_power,subst_inst1,subst_inst2,
    InductTactics.subst_one,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem orbitRows_integer {Γ : List (Fm PTm 1)} {S d : PTm 1}
    (U : PTm 2) (k l : PTm 1) (is' : Γ ⊢[PRAAx] integerRect S d d)
    (iu : Γ ⊢[PRAAx] integerRect (inst2 U l (var 0)) one d) :
    Γ ⊢[PRAAx] integerRect (inst3 (orbitRows U S d) k l (var 0)) one d := by
  rw [orbitRows_at]
  exact integer_mul iu (integer_power k is')

def PlaceRows.orbit (U V : PTm 2) (S d : PTm 1) : PlaceRows :=
  ⟨orbitRows U S d, orbitRows V S d⟩

@[simp] theorem PlaceRows.orbit_real (U V : PTm 2) (S d k l : PTm 1) :
    (PlaceRows.orbit U V S d).real k l =
      matMul (inst2 U l (var 0)) (power S d k) one d d :=
  orbitRows_at U S d k l

@[simp] theorem PlaceRows.orbit_imag (U V : PTm 2) (S d k l : PTm 1) :
    (PlaceRows.orbit U V S d).imag k l =
      matMul (inst2 V l (var 0)) (power S d k) one d d :=
  orbitRows_at V S d k l

#print axioms orbitRows_at
#print axioms orbitRows_integer
#print axioms PlaceRows.orbit_real
#print axioms PlaceRows.orbit_imag

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
